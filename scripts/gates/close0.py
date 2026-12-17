"""Check Stage 0 artifacts without invoking the solver. Preserve timeouts in all counts."""
from collections import Counter
from pathlib import Path
from validate import rows, regression, export, replay
from hashlib import sha256
import json, sys

o=Path(sys.argv[1])
old=o/"stage0"
cloud=o/"cloud"/"stage0"
baseline=json.loads((cloud/"baseline.json").read_text())
arms=[]
for n in (0,1):
    d=cloud/f"fb{n}"
    meta=json.loads((d/"meta_residual.json").read_text())
    assert meta["bin_sha256"]==baseline["bin_sha256"]=="0a3bb6eca922505c13aab207276fb2c7e7b2170cb9dccfd70b1a575eeb8986b7"
    assert sha256((d/"out.jsonl").read_bytes()).hexdigest()==meta["output_sha256"]
    assert meta["workers"]==26 and meta["count"]==683
    a=rows(d/"audited.jsonl")
    assert a.keys()==rows(o/"fixtures"/"cohorts.jsonl").keys()
    arms.append(a)
assert baseline["flags"]==dict(LEANDIFF_PASS2_RESIDUAL="1", LEANDIFF_RESIDUAL_RAW_FALLBACK="0",
    LEANDIFF_RESIDUAL_RECURSIVE="1",LEANDIFF_GROUND_RFL_FIX="1",
    LEANDIFF_DEF_RECONSTRUCT="1",LEANDIFF_DOMAIN_RESEARCH="1")
ok={i for i in arms[0] if all(a[i]["status"]=="OK" for a in arms)}
diff={k:sorted(i for i in ok if arms[0][i][k]!=arms[1][i][k]) for k in ("proved_neg_T","in_domain","has_concrete_witness")}
regs=regression(o/"fixtures",old/"regression",arms[0])
ex=export(o/"fixtures",old/"export.jsonl")
rep=replay(old,cloud/"replay3.jsonl")
audit=rows(cloud/"replay3.jsonl","id")
if (cloud/"inline.jsonl").exists():
    for i,extra in rows(cloud/"inline.jsonl","id").items():
        before,after=audit[i]["audit"],extra["audit"]
        assert before["axioms"]==after["axioms"] and before["status"]==after["status"]
        assert before.get("assignment")==after.get("assignment") and after["inline_body"]
        audit[i]=extra
assert all(r["audit"]["inline_body"] for r in audit.values())
reg_statuses={i:audit[i]["audit"]["status"] for i in ("test_1145","test_0923","test_1262","test_0530","frx_pair_formalrx_0518")}
touts=[sorted(i for i in a if a[i]["status"]!="OK") for a in arms]
stats=dict(baseline=baseline,paired_delta=diff,timeout_ids=touts,regression=regs,
           export=ex,replay=rep,examples=reg_statuses,solver_scope="historical R proof replay only",
           local_neg_checked=sum(r["audit"].get("local_neg_axioms") is not None for r in audit.values()),
           inline_checked=sum(r["audit"]["inline_body"] for r in audit.values()))
(o/"gate0.json").write_text(json.dumps(stats,indent=2)+"\n")
print(json.dumps(stats,indent=2))
if any(diff.values()) or baseline["paired0"]["arm_ms"]>baseline["paired1"]["arm_ms"]:
    raise RuntimeError("Inspect paired changes before selecting fallback")
