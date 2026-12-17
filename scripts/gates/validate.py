"""Fail closed on missing IDs, certificate or attribution drift. No Lean proof is inferred from a result string."""
from collections import Counter
from pathlib import Path
import csv, json, sys

ALLOWED={"propext","Classical.choice","Quot.sound"}
HARD={"CERTIFIED_SHARED_CONC_SEP","CERTIFIED_IN_DOMAIN_DISJUNCTIVE","CERTIFIED_PREMISE_SEP"}
SOFT={"ONLY_NEG_A_DOMAIN_UNVERIFIED","VERIFIED_OFF_DOMAIN"}

def rows(p,key="sample_id"):
    a=[json.loads(line) for line in p.open() if line.strip()]
    d={r[key]:r for r in a}
    assert len(d)==len(a), str(p)
    return d

def assert_axioms(a):
    assert isinstance(a,list) and set(a)<=ALLOWED, a

def check(r):
    assert r["status"]=="OK" and r["alignment_complete"],(r.get("sample_id"),r.get("status"))
    cs=r["certificates"]
    for c in cs:
        assert c["kernelVerified"] and c["theoremType"]
        assert_axioms(c["axioms"])
    kinds=[c["certKind"] for c in cs]
    if r["arm"] in ("residual","logical"):
        assert any(t.startswith("residual_exact_") for t in kinds),kinds
        assert any(t.startswith("residual_suff_exact_") for t in kinds),kinds
    assert r["refutedTarget"] == r["proved_neg_T"] == bool(r["inDomainSepStatus"]) == bool(r["winningPath"]) == bool(r["liftKind"])
    if r["refutedTarget"]:
        assert not r["proved_target"] and r["cert_kind"] in kinds
        assert r["inDomainSepStatus"] in HARD|SOFT
        assert r["in_domain"] == (r["inDomainSepStatus"] in HARD)
        fb=any(s in {"raw_pre_fallback","raw_conc_fallback"} for s in r["winningPath"])
        assert not fb or r["triedRawFallback"]
        if r["arm"]=="residual": assert fb==("fallback" in r["cert_kind"])
    else:
        assert not r["universeSpecialized"] and not r["concreteWitness"] and not r["in_domain"]
    if r["proved_target"]:
        assert "exact_true_branch" in kinds or ("proved_B" in kinds and
                bool({"positive_from_A","positive_components"} & set(kinds)))
    return len(cs)

def regression(fixtures, folder, previous=None):
    a=rows(folder/"real15.jsonl")
    b=rows(folder/"logical1.jsonl")
    assert a.keys()==rows(fixtures/"real15.jsonl").keys() and len(a)==15
    assert b.keys()==rows(fixtures/"logical1.jsonl").keys() and len(b)==1
    count=sum(check(r) for r in [*a.values(),*b.values()])
    t=b["frx_pair_formalrx_3741"]
    assert t["proved_target"] and t["residual_stmt"]=="True" and t["num_matchings"]>1
    if previous is not None:
        for i,r in a.items():
            for k in ("target_stmt","num_matchings","target_ast_nodes","residual_stmt","residual_ast_nodes","residual_ops"):
                assert previous[i][k]==r[k],(i,k)
            assert r["refutedTarget"]==previous[i]["proved_neg_T"],i
    txt=(folder/"synthetic.log").read_text()
    assert "SYNTHETIC_6_OK" in txt and txt.count("kernel-ok ")==6 and "error" not in txt
    return {"real":len(a)+len(b),"synthetic":6,"certificates_real":count}

def export(fixtures,f):
    a=rows(f,"id")
    assert a.keys()==rows(fixtures/"imo11.jsonl","id").keys() and len(a)==11
    for i,r in a.items():
        d=r["result"]
        assert d["verified"] and len(d["arms"])==len(d["rfl_axioms"])==3
        for axs in d["rfl_axioms"]:assert_axioms(axs)
        text=d["aux_context"]+"\n"+"\n".join(d["arms"])
        assert all(token not in text for token in ["theorem ", "sorry", "StatDiffRef.answer","StatDiffRef.solution","_proof_"])
        if "Imo2003" in i: assert "StatDiffRef.S" in d["aux_context"]
        else:assert "ldProtected0" in d["aux_context"] and len(d["protected_inputs"])==1
        if "Imo2026" in i:
            for n in ["pieceLengths","firstPlayerShare","AdmissibleMark","L","V"]:
                assert f"def StatDiffRef.{n} " in d["aux_context"]
    return {"pairs":len(a),"rfl":len(a)*3}

def replay(root,f):
    a=rows(f,"id")
    assert len(a)==150 and a.keys()==rows(root/"haiku150b.jsonl","id").keys()
    d={i:r['audit'] for i,r in a.items()}
    for i,r in d.items():
        assert r.get("verified_neg_R"), (i,r)
        for k,x in r.items():
            if k.endswith("axioms") and x is not None:assert_axioms(x)
        if r["status"]=="CERTIFIED_SHARED_CONC_SEP":
            assert r["assignment"] and r["pre_axioms"] is not None and r["local_neg_axioms"] is not None
        if r["status"]=="VERIFIED_OFF_DOMAIN":
            assert r["assignment"] and r["neg_pre_axioms"] is not None and r["local_neg_axioms"] is not None
    return dict(n=len(d),assignments=sum("assignment" in r for r in d.values()),
                specialized=sum(r["levelZero"] for r in d.values()), statuses=Counter(r["status"] for r in d.values()))

if __name__=="__main__":
    root=Path(sys.argv[1])
    print(json.dumps(regression(root/"fixtures",root/sys.argv[2],rows(Path(sys.argv[3])) if len(sys.argv)>3 else None),indent=2))
