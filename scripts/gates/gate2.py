"""Fixed sample audit. Hits count pairs once. Timing includes the watchdog budget."""
from gate1 import *

ARMS = {"base":"none","g2":"G2","g3":"G3","g4":"G4","eq":"EQ","shared":"SHARED",
        "g5":"G5","full":"G2,G3,G4,EQ,SHARED"}
NAMES={"G2":"G2","G3":"G3_DROP","G4":"G4","EQ":"E_EQ_TEST","SHARED":"E_SHARED_IFF","G5":"G5"}

def evidence(root,fixed):
    prior=root/"cloud"/"stage1fixed"
    d,m=read_arm(prior/"evidence","evidence",fixed)
    for i,r in list(d.items()):
        if is_ok(r): continue
        f=prior/"setup-repeat"/i
        meta=json.loads((f/"meta_evidence.json").read_text())
        assert m["bin_sha256"]==meta["bin_sha256"] and snapshot(f/"out.jsonl")==meta["output_sha256"]
        d[i]=rows(f/"out.jsonl")[i]
    evidence_audit(d)
    return d

def slices(root,fixed):
    key=rows(root/"fixtures"/"cohorts.jsonl")
    assert key.keys()==rows(fixed).keys()
    groups={"all":list(key)}
    groups.update({k:[i for i in key if key[i][k]] for k in ("dev","nondev","clean")})
    assert list(map(len,groups.values()))==[683,84,599,576]
    return groups

def stats(a,base,ids):
    ok=[i for i in ids if is_ok(a[i])]
    common=[i for i in ok if is_ok(base[i])]
    def g(i): return a[i]["diagnostics"]["generation"]
    def count(key): return sum(bool(a[i][key]) for i in ok)
    hits=[i for i in ok if g(i)["exactFired"]]
    failed=[i for i in ok if g(i)["exactRejected"]]
    def sumkey(d,key): return sum(d[i][key] for i in common)
    return dict(n=len(ids),ok=len(ok),timeouts=sum(a[i]["status"]==ARM_TIMEOUT for i in ids),
                hit_pairs=len(hits),hits=hits,by_rule=Counter(s for i in hits for s in set(g(i)["exactFired"])),
                verified_ops=sum(len(g(i)["exactFired"]) for i in ok),rejected_ops=sum(len(g(i)["exactRejected"]) for i in ok),
                rejected_ids=failed,certificates=sum(len(a[i]["certificates"]) for i in ok),
                ast=sum(a[i]["residual_ast_nodes"] for i in ok),common=len(common),
                delta_ast=sumkey(a,"residual_ast_nodes")-sumkey(base,"residual_ast_nodes"),
                ms=sum(a[i]["arm_ms"] or 0 for i in ids),paired_delta_ms=sumkey(a,"arm_ms")-sumkey(base,"arm_ms"),
                rules_ms=sum(g(i)["exactMs"] for i in ok),
                **{k:count(k) for k in METRICS},solved=count("proved_neg_T")+count("proved_target"))

def main(root,fixed):
    ev=evidence(root,fixed)
    groups=slices(root,fixed)
    path=root/"cloud"/"stage2"
    lock=json.loads((root/"stage2"/"tests"/"summary.json").read_text())
    assert all(t["tests"]==27 for t in lock.values())
    local=rows(root/"stage2/tests/default/real20.jsonl")
    for suffix,code in [("0518","E_SHARED_IFF"),("2401","E_EQ_TEST"),("0230","G4"),
                        ("0647","G3_DROP"),("0739","G4"),("0677","G2")]:
        r=local["frx_pair_formalrx_"+suffix]
        assert code in r["diagnostics"]["generation"]["exactFired"] and code in r["residual_ops"]
    units=(root/"s2unitsFinal.log").read_text()
    assert "EXACT_CASES_DONE" in units and "error:" not in units and units.count("ExactTests.")==25
    prev=path.parent/"stage1fixed"/"a"
    out={"local":lock,"independent":{},"comparisons":{},"totals":{}}
    bins=set()
    arms={}
    warnings={}
    for name,flag in ARMS.items():
        a,m=read_arm(path/name,"residual",fixed,True,False)
        assert m["env"]["LEANDIFF_EXACT_RULES"]==flag and m["timing_sha256"]==snapshot(prev/"out.jsonl")
        bins.add(m["bin_sha256"])
        audit_arm(a,ev,True,False)
        arms[name]=a
        totals=out["totals"][name]=dict(**tallies(a),wall=m["wall_sec"],workers=m["workers"])
        s=out["independent"][name]={k:stats(a,arms["base"],ids) for k,ids in groups.items()}
        assert set(s["all"]["by_rule"]) <= {NAMES[x] for x in flag.split(",") if x in NAMES}
        c=out["comparisons"][name]=compare(arms["base"],a)
        losses={k:d["losses"] for k,d in c["deltas"].items() if d["losses"]}
        problems=dict(failures=totals["failures"],rejected=s["all"]["rejected_ids"],losses=losses,
                      larger=c["changed_larger"],additional_timeouts=c["new_timeouts"],iff=c["iff_proof_losses"])
        if any(problems.values()):warnings[name]={k:v for k,v in problems.items() if v}
    assert len(bins)==1
    out["vs_previous"]=compare(rows(prev/"out.jsonl"),arms["base"])
    out["attention"]=warnings
    (root/"gate2.json").write_text(json.dumps(out,indent=2)+"\n")
    with (root/"stage2"/"results.csv").open("w") as file:
        for label in groups:
            for name in ARMS:
                row={"cohort":label,"arm":name,**out["independent"][name][label]}
                for k in ("hits","by_rule","rejected_ids"): del row[k]
                if label=="all" and name=="base":
                    w=csv.DictWriter(file,fieldnames=list(row))
                    w.writeheader()
                w.writerow(row)
                if label=="all":
                    print(name,*[row[k] for k in ("ok","hit_pairs","verified_ops","rejected_ops","delta_ast","solved","in_domain","has_concrete_witness","ms")])
    print("review",warnings)
    return out

if __name__=="__main__":main(*map(Path,sys.argv[1:]))
