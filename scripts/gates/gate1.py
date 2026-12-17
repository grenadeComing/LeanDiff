"""Paired A audit. Keep timeouts in denominators and flag every individual loss."""
from collections import Counter
from hashlib import sha256
import csv, json
from pathlib import Path
import sys
from validate import assert_axioms, check, regression, rows

ARM_TIMEOUT = "ARM_TIMEOUT_120S"
METRICS = ("proved_neg_T","in_domain","has_concrete_witness","proved_target")

def is_ok(r):
    return r["status"]=="OK"

def snapshot(p):
    return sha256(p.read_bytes()).hexdigest()

def read_arm(p, arm, fixed, reuse=None, one=None):
    m=json.loads((p/f"meta_{arm}.json").read_text())
    assert snapshot(p/"out.jsonl")==m["output_sha256"] and snapshot(fixed)==m["input_sha256"]
    a=rows(p/"out.jsonl")
    assert list(a)==list(rows(fixed)) and len(a)==683
    if reuse is not None:
        assert m["env"]["LEANDIFF_REUSE"]==str(int(reuse)) and m["env"]["LEANDIFF_ONEWAY"]==str(int(one))
        assert m["arm_timeout_sec"]==120
    assert m["env"]["LEANDIFF_RESIDUAL_RAW_FALLBACK"]=="0"
    assert all(m["env"]["LEANDIFF_"+s]=="1" for s in (
        "PASS2_COMPONENT","PASS2_RESIDUAL","RESIDUAL_RECURSIVE","GROUND_RFL_FIX",
        "DEF_RECONSTRUCT","DOMAIN_RESEARCH"))
    return a,m

def evidence_audit(ev):
    types=Counter()
    points=Counter()
    for i,r in ev.items():
        assert is_ok(r) and r["alignment_complete"] and len(r["diagnostics"])==r["num_matchings"],i
        for fs in r["diagnostics"]:
            idx=set()
            for f in fs:
                key=(f["component"],f["reverse"])
                assert key not in idx and (not f["specialized"] or f["negative"]), i
                idx.add(key)
                assert_axioms(f["axioms"])
                assert_axioms(f["point_axioms"])
                if f["point_verified"]:
                    assert f["negative"]
                    points[f["component"]]+=1
                types[f["component"]+("_neg" if f["negative"] else "_pos")]+=1
    return {"pairs":len(ev),"matches":sum(r["num_matchings"] for r in ev.values()),
            "points":points,"directions":types,"arm_ms":sum(r["arm_ms"] for r in ev.values())}

def audit_arm(d,ev,reuse,one):
    for i,r in d.items():
        if r["status"]==ARM_TIMEOUT: continue
        if not is_ok(r):
            assert not (r.get("proved_neg_T") or r.get("proved_target") or r.get("certificates")),i
            continue
        assert r["status"]=="OK",(i,r["status"])
        check(r)
        assert all(r[k]==ev[i][k] for k in ("target_stmt","target_ast_nodes","num_matchings")),i
        diag=r["diagnostics"]
        assert diag["evidence"]==(ev[i]["diagnostics"] if reuse else []),i
        g=diag["generation"]
        assert one or not g["oneWay"]
        assert reuse or not g["closed"]+g["negative"]
        if g["oneWay"]: assert one
        if r["proved_target"]:assert r["residual_stmt"]=="True"
        if r["cert_kind"]=="exact_all_branches":assert r["residual_stmt"]=="False"

def tallies(a):
    good=[r for r in a.values() if is_ok(r)]
    diag=[r["diagnostics"] for r in good]
    stats=[d["generation"] for d in diag]
    return dict(n=len(a),status=Counter(r["status"] for r in a.values()),
        timeout_ids=[i for i,r in a.items() if r["status"]==ARM_TIMEOUT],
        failures={i:r["status"] for i,r in a.items() if not is_ok(r) and r["status"]!=ARM_TIMEOUT},
        **{k:sum(bool(r[k]) for r in good) for k in METRICS},
        by_status=Counter(r["inDomainSepStatus"] for r in good if r["proved_neg_T"]),
        by_path=Counter(s for r in good for s in r["winningPath"] or []),
        specialized=sum(r["universeSpecialized"] for r in good),
        certificates=sum(len(r["certificates"]) for r in good),
        searched_components=sum(len(g["searchedNeg"]) for g in stats),
        iff_search_successes=sum(len(g["iffHits"]) for g in stats),
        iff_search_pairs=sum(bool(g["iffHits"]) for g in stats),
        point_checks=Counter(s for g in stats for s in g["checkedPoints"]),
        iff_refuter_ids=[r["sample_id"] for r in good if r["diagnostics"]["iff_refuter_lemmas"]],
        one_way_ids=[r["sample_id"] for r in good if r["diagnostics"]["generation"]["oneWay"]],
        ast=sum(r["residual_ast_nodes"] for r in good),
        arm_budget_ms=sum(r["arm_ms"] or 0 for r in a.values()),
        read_and_reverify_ms=sum(d["evidence_ms"] for d in diag),
        **{k:sum(g[k] for g in stats) for k in ("refuteCalls","simplifyCalls","searchMs")},
        **{k:Counter(s for g in stats for s in g[k]) for k in ("closed","negative","oneWay")})

def compare(a,b):
    assert a.keys()==b.keys()
    both=[i for i in a if is_ok(a[i]) and is_ok(b[i])]
    def has(r,k):
        return is_ok(r) and bool(r.get(k))
    changes={k:dict(gains=[i for i in a if has(b[i],k) and not has(a[i],k)],
                    losses=[i for i in a if has(a[i],k) and not has(b[i],k)]) for k in METRICS}
    def used(r,key):
        return is_ok(r) and bool(r["diagnostics"][key])
    lost_iff=[i for i in a if used(a[i],"iff_refuter_lemmas") and not has(b[i],"proved_neg_T")]
    changed=[i for i in both if a[i]["residual_stmt"]!=b[i]["residual_stmt"]]
    oriented=[i for i in both if b[i]["diagnostics"]["generation"]["oneWay"]]
    lost_route=[i for i in oriented if a[i]["proved_neg_T"] and "evidence_unconditional" not in a[i]["winningPath"]
                and "evidence_unconditional" in (b[i]["winningPath"] or [])]
    def store(r,k):
        return set(r["diagnostics"]["generation"][k])
    def missing(src,dest):
        return {i:sorted(store(a[i],src)-store(b[i],dest)) for i in both
                if store(a[i],src)-store(b[i],dest)}
    lost_component=missing("searchedNeg","searchedNeg")
    lost_special=missing("iffHits","searchedNeg")
    def count_open(r):
        # Exact single-branch case. R_AND_CONGR occurs only when both parts survive.
        if r["residual_stmt"] in ("True","False"): return 0
        return 1+int("R_AND_CONGR" in r["residual_ops"])
    singles=[i for i in both if a[i]["num_matchings"]==1]
    def pair(ids):
        return [{k:v for k,v in tallies({i:d[i] for i in ids}).items() if isinstance(v,int)}
                for d in (a,b)]
    return dict(single_branch_pairs=len(singles),
            open_components_single=[sum(count_open(d[i]) for i in singles) for d in [a,b]],
            newly_closed_single=[i for i in singles if count_open(a[i])>count_open(b[i])],
            deltas=changes,common_completed=pair(both),changed=changed,changed_counts=pair(changed),
            lost_search_components=lost_component,lost_iff_search_components=lost_special,
            iff_path_changes=missing("iffHits","iffHits"),
            one_way_counts=pair(oriented),iff_proof_losses=lost_iff,masked_search_losses=lost_route,
            changed_larger=[i for i in changed if b[i]["residual_ast_nodes"]>a[i]["residual_ast_nodes"]],
            new_timeouts=[i for i in a if is_ok(a[i]) and b[i]["status"]==ARM_TIMEOUT],
            closed_from_nonunit=[i for i in both if b[i]["residual_stmt"] in ("True","False")
                                 and a[i]["residual_stmt"] not in ("True","False")])

def paired_local(root):
    result={}
    arms=[]
    ev=rows(root/"stage1fixed"/"local"/"evidence.jsonl")
    result["evidence"]=evidence_audit(ev)
    assert "POINT_1145_OK" in (root/"stage1fixed"/"point.log").read_text()
    for name in ("a","b"):
        folder=root/"stage1fixed"/name
        ds=rows(folder/"real15.jsonl")
        audit_arm(ds,ev,True,name=="b")
        result[name]=dict(regression=regression(root/"fixtures",folder),contract=tallies(ds))
        arms.append(ds)
    d=compare(*arms)
    result["paired"]=d
    for a in arms:
        r=a["test_1145"]
        assert r["concreteWitness"] and r["proved_neg_T"]
        assert all(c["kernelVerified"] for c in r["certificates"])
    assert "typed_proof" in arms[1]["test_1145"]["diagnostics"]["generation"]["checkedPoints"]
    assert arms[1]["test_1145"]["winningPath"]==["residual_conc"]
    assert not d["lost_iff_search_components"] and not d["lost_search_components"]
    assert not any(v["losses"] for v in d["deltas"].values()),d["deltas"]
    (root/"stage1fixed"/"paired.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

def main(root,fixed):
    stage=root/"cloud"/"stage1fixed"
    out={"local":paired_local(root)}
    ev,meta=read_arm(stage/"evidence","evidence",fixed)
    # Standalone evidence collection is outside the 120 s residual clock. Never
    # replace a residual timeout. Retain initial failed collection and its cost.
    retries={}
    for i,row in list(ev.items()):
        if is_ok(row):continue
        assert row["status"]=="ARM_TIMEOUT_900S"
        sub=stage/"setup-repeat"/i
        m=json.loads((sub/"meta_evidence.json").read_text())
        assert m["bin_sha256"]==meta["bin_sha256"] and m["env"]==meta["env"]
        assert snapshot(sub/"out.jsonl")==m["output_sha256"] and snapshot(sub/"input.jsonl")==m["input_sha256"]
        assert rows(sub/"input.jsonl")=={i:rows(fixed)[i]}
        repeated=rows(sub/"out.jsonl")
        assert list(repeated)==[i] and is_ok(repeated[i])
        retries[i]=dict(first_status=row["status"],first_ms=row["arm_ms"],second_ms=repeated[i]["arm_ms"],
                        repeat_wall_s=m["wall_sec"],repeat_budget=m["arm_timeout_sec"])
        ev[i]=repeated[i]
    out["harvest"]=dict(**evidence_audit(ev),first_wall_s=meta["wall_sec"],preparation_retries=retries,
                        total_ms=sum(r["arm_ms"] for r in ev.values())+sum(r["first_ms"] for r in retries.values()))
    arms={}
    bins=set()
    for name,reuse,one in (("control",False,False),("a",True,False),("b",True,True)):
        ds,m=read_arm(stage/name,"residual",fixed,reuse,one)
        bins.add(m["bin_sha256"])
        audit_arm(ds,ev,reuse,one)
        arms[name]=ds
        out[name]=dict(**tallies(ds),wall_s=m["wall_sec"],workers=m["workers"])
    assert bins=={meta["bin_sha256"]}
    if (stage/"initial-ready.json").exists():
        initial=set(json.loads((stage/"initial-ready.json").read_text()))
        orders=[]
        for name in ["a","b"]:
            files=(stage/name/"shards_residual").glob("shard_*_order.json")
            orders.append([json.loads(p.read_text()) for p in sorted(files)])
        assert orders[0]==orders[1]
        early=[i for seq in orders[0] for i in seq[0]]
        later=[i for seq in orders[0] for i in seq[1]]
        assert set(early)==initial and set(later)==set(ev)-initial
        assert len(early)+len(later)==len(ev)
        out["waves"]=[len(early),len(later)]
    out["binary"]=next(iter(bins))
    assert all(arms[n] and len(arms[n])==683 for n in arms)
    cohorts=rows(root/"fixtures"/"cohorts.jsonl")
    assert cohorts.keys()==ev.keys()
    def trace(r):
        if not is_ok(r):return (r["status"],)*10
        g=r["diagnostics"]["generation"]
        return ("+".join(r["winningPath"] or []) or ("proved" if r["proved_target"] else "open"),
                r["inDomainSepStatus"],int(bool(r["concreteWitness"])),r["residual_ast_nodes"],
                len(g["closed"]),len(g["oneWay"]),len(g["searchedNeg"]),len(g["iffHits"]),
                g["searchMs"],r["arm_ms"])
    with (root/"stage1fixed"/"paired683.csv").open("w",newline="") as stream:
        w=csv.writer(stream)
        cols=["result","domain","concrete","ast","reused_parts","oriented","direct_hits","iff_hits","search_ms","arm_ms"]
        w.writerow(["sample_id","dev","clean","matches"]+[name+"_"+k for name in arms for k in cols])
        for i in ev:
            w.writerow([i,int(cohorts[i]["dev"]),int(cohorts[i]["clean"]),ev[i]["num_matchings"]]+[k for d in arms.values() for k in trace(d[i])])
    out["cohorts"]={}
    for group in ("all","dev","nondev","clean"):
        ids=[i for i in ev if group=="all" or cohorts[i][group]]
        common=[i for i in ids if all(is_ok(d[i]) for d in arms.values())]
        def report(d,indices):
            t=tallies({i:d[i] for i in indices})
            return {k:v for k,v in t.items() if isinstance(v,int) or k=="status"}
        out["cohorts"][group]={name:{"all":report(d,ids),"joint":report(d,common)} for name,d in arms.items()}
    out["1a"]=compare(arms["control"],arms["a"])
    out["1b"]=compare(arms["a"],arms["b"])
    for name in ["1a","1b"]:
        d=out[name]
        print(name,d["deltas"],"masked search",d["masked_search_losses"],"lost iff",d["iff_proof_losses"])
    out["issues"]={name:dict(losses={k:x["losses"] for k,x in out[name]["deltas"].items() if x["losses"]},
            lost_iff=out[name]["lost_iff_search_components"],masked=out[name]["masked_search_losses"],
            component_losses=out[name]["lost_search_components"],timeouts=out[name]["new_timeouts"])
            for name in ["1a","1b"]}
    (root/"gate1.json").write_text(json.dumps(out,indent=2,ensure_ascii=False)+"\n")
    if any(out[n]["failures"] for n in arms):
        raise SystemExit("HOLD: non-timeout arm failures. See gate1.json. Do not exclude from full comparison.")
    regression_1b=out["issues"]["1b"]
    if any(regression_1b[k] for k in ("losses","lost_iff","masked","component_losses")):
        raise SystemExit("HOLD: inspect 1b paired search and witness evidence in gate1.json")
    if out["issues"]["1a"]["losses"]:
        raise SystemExit("HOLD: inspect 1a paired losses in gate1.json")

if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
