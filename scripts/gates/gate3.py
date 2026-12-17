"""Audit fixed A versus symmetric B and its two representations.
Timeout rows stay in the denominator even when generation finished earlier.
"""
from gate2 import *
from collections import defaultdict
from itertools import combinations

MODES={"contract":"A","raw":"B_RAW","basic":"B_BASIC","full":"B"}
LABELS={"raw":"T_B","basic":"R_basic_B","full":"R_full_B"}

def logged(folder,local=False):
    logs=[folder/"run.log"] if local else sorted((folder/"shards_residual").glob("shard_*.log"))
    src,gen={},{}
    for file in logs:
        for line in file.read_text().splitlines():
            if line.startswith("@@ALIGN "): rec=src
            elif line.startswith("@@GEN "): rec=gen
            else:continue
            obj=json.loads(line.split(" ",1)[1])
            i=obj["id"]
            if i in rec: assert rec[i]==obj,(file,i)
            rec[i]=obj
    return src,gen

def outcome(r):
    if not is_ok(r):return "timeout" if r["status"]==ARM_TIMEOUT else "error"
    return "proved" if r["proved_target"] else "refuted" if r["proved_neg_T"] else "open"

def validate_layout(d,name):
    assert d["profile"]==LABELS[name]
    n=d["residualNodes"]
    assert (d["layout"]=="compressed")==(n<d["oneGuardNodes"])
    assert d["oneGuardNodes"] <= d["bNodes"]
    if name=="raw":
        assert n==d["bNodes"] and d["layout"]=="unreduced"
    else:
        assert n<=d["oneGuardNodes"]
        assert (d["layout"]=="split_only")==(
            n>=d["oneGuardNodes"] and any(len(t)==2 for t in d["components"]))
    for k in "ABE":assert abs(d["rOver"+k]-n/d[k.lower()+"Nodes"])<2e-6

def check_all(name,data,src,gen):
    assert data.keys()==src.keys()
    for i,r in data.items():
        m=src[i]
        assert m["complete"] and m["perms"]
        if i in gen:
            z=gen[i]
            assert_axioms(z["exact"])
            assert_axioms(z["suff"])
            if name!="contract":
                d=z["domain"]
                validate_layout(d,name)
                assert d["oneGuardNodes"]==z["size_cap"] and z["ast"]==d["residualNodes"]
                assert len(d["guards"])==len(d["components"])==len(m["perms"])
                assert (d["aNodes"],d["eNodes"])==(m["a_nodes"],m["raw_nodes"])
            else:assert z["ast"]<z["size_cap"]==m["a_nodes"]
        if r["status"]==ARM_TIMEOUT:continue
        assert is_ok(r),(name,i,r.get("error"),r["status"])
        check(r)
        assert i in gen and gen[i]["ast"]==r["residual_ast_nodes"]
        assert not r["diagnostics"]["generation"]["exactRejected"]
        assert r["num_matchings"]==len(m["perms"])
        if name=="contract":continue
        d=r["diagnostics"]["domain"]
        validate_layout(d,name)
        assert d["residualNodes"]==r["residual_ast_nodes"] and d["bNodes"]==r["target_ast_nodes"]
        assert d["b"]==outcome(r).upper()
        kinds={c["certKind"] for c in r["certificates"]}
        assert {"A_to_B","B_iff_one_guard","B_to_L","L_to_E"}<=kinds
        if r["proved_target"]:
            assert {"proved_B","proved_L","proved_E"}<=kinds
            assert d["logical"]==d["closedIff"]=="PROVED"
        if r["proved_neg_T"]:
            assert r["in_domain"] and {"refuted_B","refuted_A"}<=kinds
            assert d["a"]=="REFUTED" and d["closedIff"]==d["logical"]=="OPEN"
        if d["a"]=="PROVED": assert r["proved_target"]
        if name=="raw":assert r["residual_stmt"]==r["target_stmt"]

def compare_targets(arms):
    b=[k for k in arms if k!="contract"]
    for x,y in combinations(b,2):
        for i,r in arms[x].items():
            q=arms[y][i]
            if is_ok(r) and is_ok(q):
                assert r["target_stmt"]==q["target_stmt"] and r["target_ast_nodes"]==q["target_ast_nodes"],(i,x,y)
                assert {outcome(r),outcome(q)}!={"proved","refuted"},(i,x,y)
    if "contract" in arms:
        for x in b:
            for i,r in arms[x].items():
                assert not (outcome(arms["contract"][i])=="proved" and outcome(r)=="refuted"),i

def local_check(root):
    a={}
    manifests=[]
    for name in LABELS:
        f=root/"stage3"/name
        ds=a[name]=rows(f/"out.jsonl")
        assert ds.keys()==rows(root/"stage2/tests/real20.jsonl").keys()
        src,gen=logged(f,True)
        check_all(name,ds,src,gen)
        manifests.append(src)
    assert all(x==manifests[0] for x in manifests)
    compare_targets(a)
    for i,r in a["full"].items():
        x=r["diagnostics"]["solver_export"]
        assert x["verified"] and len(x["arms"])==len(x["rfl_axioms"])==3,i
        for axioms in x["rfl_axioms"]:assert_axioms(axioms)
        assert not any(key in x["aux_context"] for key in ("theorem ","sorry","_proof_","StatDiffRef.answer"))
        if "Imo2003" in i:assert "StatDiffRef.S" in x["aux_context"]
    for n in LABELS:
        for i in rows(root/"fixtures/herstein.jsonl"):
            q=a[n][i]
            assert q["concreteWitness"] and q["universeSpecialized"] and q["inDomainSepStatus"]=="CERTIFIED_PREMISE_SEP"
    logical=rows(root/"stage3/logical/logical1.jsonl")
    assert len(logical)==1 and check(logical["frx_pair_formalrx_3741"])>=3 and logical["frx_pair_formalrx_3741"]["proved_target"]
    syn=(root/"s3synthetic.log").read_text()
    assert "SYNTHETIC_6_OK" in syn and syn.count("kernel-ok ")==6 and "error" not in syn
    tests=(root/"s3unitsFinal.log").read_text()
    assert "DOMAIN_OK" in tests and tests.count("domain-ok ")==5 and "error" not in tests
    controls=(root/"stage3/ctl2.log").read_text()
    assert "error" not in controls and controls.count("control-ok ")==5
    return dict(real=len(a["full"])+1,synthetic=6,tests=len(a["full"])+7,domainControls=5,
                offlineProofs=5,profiles=len(a),roundtrip=3*len(a["full"]),
                certs={k:sum(len(r['certificates']) for r in v.values()) for k,v in a.items()})


def cross(x,y,ids):
    m=defaultdict(Counter)
    for i in ids:m[outcome(x[i])][outcome(y[i])]+=1
    return m

def summary(a,gen,ids):
    ok=[i for i in ids if is_ok(a[i])]
    gs=[gen[i] for i in ids if i in gen]
    ds=[z["domain"] for z in gs if "domain" in z]
    times=[a[i]["arm_ms"] for i in ok]
    return dict(n=len(ids),status=Counter(outcome(a[i]) for i in ids),
        domain=sum(a[i]["in_domain"] for i in ok),
        concrete=sum(bool(a[i]["concreteWitness"]) for i in ok),
        concreteDomain=sum(bool(a[i]["concreteWitness"]) and a[i]["in_domain"] for i in ok),
        specialized=sum(a[i]["universeSpecialized"] for i in ok),
        completed=len(ok),generated=len(gs),ast=sum(z["ast"] for z in gs),
        total_ms=sum(a[i]["arm_ms"] or 0 for i in ids),
        setup_ms=sum(a[i]["setup_ms"]+a[i]["elab_ms"]+a[i]["diagnostics"]["evidence_ms"] for i in ok),
        certs=sum(len(a[i]["certificates"]) for i in ok),
        refutations=Counter(a[i]["inDomainSepStatus"] for i in ok if a[i]["proved_neg_T"]),
        layouts=Counter(d["layout"] for d in ds),
        reduced_to_unit=sum(z["ast"]==1 for z in gs),
        mixed_remaining=sum(any(len(x)==2 for x in d["components"]) for d in ds),
        one=sum(d["oneGuardNodes"] for d in ds),a=sum(d["aNodes"] for d in ds),
        b=sum(d["bNodes"] for d in ds),e=sum(d["eNodes"] for d in ds),
        beats_a=sum(d["residualNodes"]<d["aNodes"] for d in ds),
        beats_e=sum(d["residualNodes"]<d["eNodes"] for d in ds),
        beats_b=sum(d["residualNodes"]<d["bNodes"] for d in ds),
        median_ms=sorted(times)[len(times)//2] if times else None,
        soft_overrun=[i for i in ok if a[i]["arm_ms"]>120000],
        timeout_ids=[i for i in ids if not is_ok(a[i])])

def paired(a,b,ids):
    both=[i for i in ids if is_ok(a[i]) and is_ok(b[i])]
    def solved(r):return is_ok(r) and (r["proved_target"] or r["proved_neg_T"])
    def good(r):return solved(r) and (r["proved_target"] or r["in_domain"])
    return dict(common=len(both),matrix=cross(a,b,ids),
        gains=[i for i in both if not solved(a[i]) and solved(b[i])],
        losses=[i for i in both if solved(a[i]) and not solved(b[i])],
        domainProofLost=[i for i in both if good(a[i]) and not good(b[i])],
        domainWitnessLost=[i for i in both if a[i]["in_domain"] and a[i]["concreteWitness"] and not b[i]["concreteWitness"]],
        new_timeout=[i for i in ids if is_ok(a[i]) and not is_ok(b[i])],
        recovered=[i for i in ids if not is_ok(a[i]) and is_ok(b[i])],
        lost_to_timeout=[i for i in ids if good(a[i]) and not is_ok(b[i])],
        paired_ast=[sum(x[i]["residual_ast_nodes"] for i in both) for x in (a,b)],
        paired_ms=[sum(x[i]["arm_ms"] for i in both) for x in (a,b)])

def main(root,fixed,review):
    ev=evidence(root,fixed)
    groups=slices(root,fixed)
    old={r["sample_id"]:r for r in csv.DictReader((review/"pairs_683.csv").open())}
    assert old.keys()==ev.keys()
    groups["open566"]=[i for i in ev if old[i]["open566"]=="1"]
    groups["mixed39"]=[i for i in groups["open566"] if old[i]["num_matchings"]=="1" and "R_AND_CONGR" in old[i]["ops"]]
    assert len(groups["open566"])==566 and len(groups["mixed39"])==39
    path=root/"cloud"/"stage3"
    data,logs,gens,bins={},{},{},set()
    out=dict(local=local_check(root),arms={},pairs={})
    for name,flag in MODES.items():
        f=path/name
        a,m=read_arm(f,"residual",fixed,True,False)
        bins.add(m["bin_sha256"])
        for k,v in {"TARGET":flag,"EXACT_RULES":"G2,G3,G4,EQ,SHARED","GATE_TRACE":"1","AUDIT_A":"1"}.items():
            assert m["env"]["LEANDIFF_"+k]==v
        assert m["timing_sha256"]==snapshot(path.parent/"stage1fixed/a/out.jsonl")
        data[name]=a
        src,gen=logged(f)
        logs[name]=src
        gens[name]=gen
        for i,r in a.items():
            assert len(src[i]["perms"])==ev[i]["num_matchings"]
            assert src[i]["a_nodes"]==ev[i]["target_ast_nodes"]
            if not is_ok(r):continue
            assert r["diagnostics"]["evidence"]==ev[i]["diagnostics"]
            if name=="contract":assert r["target_stmt"]==ev[i]["target_stmt"]
        check_all(name,a,src,gen)
        line=out["arms"][name]={k:summary(a,gen,ids) for k,ids in groups.items()}
        line["wall_sec"]=m["wall_sec"]
        print(name,line["all"]["status"],line["all"]["generated"],line["all"]["concrete"],line["mixed39"]["layouts"])
    assert len(bins)==1
    assert all(src==logs["contract"] for src in logs.values())
    compare_targets(data)
    out["alignment_count"]=sum(len(v["perms"]) for v in logs["full"].values())
    for n in ["contract","raw","basic"]:
        stats=out["pairs"][n]={g:paired(data[n],data["full"],ids) for g,ids in groups.items()}
        print(n,"vs full",stats["all"]["domainProofLost"],stats["all"]["domainWitnessLost"],stats["all"]["lost_to_timeout"])
    out["by_A_status"]={s:Counter(outcome(data["full"][i]) for i,r in data["contract"].items() if r.get("inDomainSepStatus")==s)
                        for s in {r.get("inDomainSepStatus") for r in data["contract"].values()} if s}
    out["gate2"]=paired(rows(path.parent/"stage2/full/out.jsonl"),data["contract"],list(ev))
    (root/"gate3.json").write_text(json.dumps(out,indent=2)+"\n")
    with (root/"stage3"/"pairs.csv").open("w") as f:
        for idx,i in enumerate(ev):
            d=gens["full"].get(i,{}).get("domain",{})
            r=data["full"][i]
            row=dict(id=i,open566=i in groups["open566"],mixed39=i in groups["mixed39"],matches=ev[i]["num_matchings"],
                     **{n:outcome(a[i]) for n,a in data.items()},**{n+"_ast":g.get(i,{}).get("ast") for n,g in gens.items()},
                     **{k:d.get(k) for k in ("aNodes","bNodes","oneGuardNodes","eNodes","layout","components","guards","rOverA","rOverB","rOverE")},
                     A_separation=data["contract"][i].get("inDomainSepStatus"),B_separation=r.get("inDomainSepStatus"),
                     witnessed=bool(r.get("concreteWitness")),B_level0=r.get("universeSpecialized"),
                     L=(r.get("diagnostics") or {}).get("domain",{}).get("logical"),
                     E=(r.get("diagnostics") or {}).get("domain",{}).get("closedIff"),
                     left_truth="NOT_RUN",right_truth="NOT_RUN")
            if idx==0:
                writer=csv.DictWriter(f,fieldnames=list(row))
                writer.writeheader()
            writer.writerow(row)

if __name__=="__main__":main(*map(Path,sys.argv[1:]))
