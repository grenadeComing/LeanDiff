"""Fail if the default changes, an instance escapes, or evidence is lost."""
from validate import *
root,base=map(Path,sys.argv[1:])
fixture=root/"fixtures"
five=rows(fixture/"herstein.jsonl")
assert len(five)==5 and 'test_0596' in five
out={}
trials=[]
for name in ("default","oneway"):
    folder=base/name
    rs=rows(folder/"real20.jsonl")
    assert len(rs)==20 and rs.keys()==five.keys()|rows(fixture/"real15.jsonl").keys()
    assert all(r["status"]=="OK" for r in rs.values()),[(i,r["status"]) for i,r in rs.items() if r["status"]!="OK"]
    for file,is_extra in [("real15",False),("herstein",True)]:
        (folder/(file+".jsonl")).write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for i,r in rs.items() if (i in five)==is_extra))
    stats=regression(fixture,folder)
    oriented=[i for i,r in rs.items() if r["diagnostics"]["generation"]["oneWay"]]
    assert bool(oriented)==(name=="oneway"),oriented
    for i in five:
        r=rs[i]
        assert check(r)==3
        assert r["universeSpecialized"] and r["concreteWitness"] and r["inDomainSepStatus"]=="CERTIFIED_PREMISE_SEP",i
        assert r["winningPath"]==["evidence_premise"] and r["liftKind"]=="contract_direction",i
        assert (i in oriented)==(name=="oneway")
    assert rs["test_1145"]["concreteWitness"]
    out[name]=dict(**stats,herstein=len(five),herstein_certificates=sum(check(rs[i]) for i in five),
                   tests=stats["real"]+stats["synthetic"]+len(five),oriented=oriented)
    trials.append(rs)
a,b=trials
for i in a:
    for k in ("proved_target","proved_neg_T","has_concrete_witness","in_domain"):
        assert not a[i][k] or b[i][k],(i,k)
print(json.dumps(out,indent=2))
