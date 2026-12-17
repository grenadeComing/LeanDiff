"""Combine original 1032d6b measurements. Retry only invalid setup attempts, keeping all original logs."""
import argparse, json, os, subprocess, sys
from collections import Counter
from pathlib import Path
from validate import rows

def load_arm(root, n, fixed):
    d=root/f"fb{n}"
    meta=json.loads((d/"meta_residual.json").read_text())
    assert meta["count"]==683 and meta["input_sha256"]=="c39a1eafd5299b306a695d33e5d1dc63d6f13d2e90d6e19469e7bbe52414f3cf"
    assert meta["arm_timeout_sec"]==120
    assert meta["env"]["LEANDIFF_RESIDUAL_RAW_FALLBACK"]==str(n)
    raw=rows(d/"out.jsonl")
    assert raw.keys()==fixed.keys()
    invalid=[i for i,r in raw.items() if r["status"].startswith("SETUP_TIMEOUT_")]
    if invalid:
        sub=d/"retry_setup"
        sub.mkdir(exist_ok=True)
        inp=sub/"input.jsonl"
        inp.write_text("".join(json.dumps(fixed[i],ensure_ascii=False)+"\n" for i in invalid))
        retry=sub/"out.jsonl"
        env={k:v for k,v in os.environ.items() if not k.startswith("LEANDIFF_")}
        env.update(meta["env"])
        subprocess.run([sys.executable,"-B",str(Path(__file__).with_name("controlled.py")),
                        "--input",str(inp),"--out",str(retry),"--arm","residual",
                        "--workers","1","--setup-timeout","900","--repo",str(root.parent/"orig")],check=True,env=env)
        retry_rows=rows(retry)
        assert retry_rows.keys()==set(invalid)
        raw.update(retry_rows)
    assert all(r["status"] in {"OK","ARM_TIMEOUT_120S"} for r in raw.values())
    (d/"audited.jsonl").write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in raw.values()))
    return raw,meta,invalid

def metrics(d,ids):
    return dict(n=len(ids),status=Counter(d[i]["status"] for i in ids),
                neg_A=sum(d[i]["proved_neg_T"] for i in ids),
                legacy_in_domain=sum(d[i]["in_domain"] for i in ids),
                witness_flag=sum(d[i]["has_concrete_witness"] for i in ids),
                arm_ms=sum(d[i]["arm_ms"] for i in ids),
                setup_ms=sum(d[i].get("setup_ms",0) for i in ids))

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve()/"stage0"
    fixed=rows(Path(sys.argv[2]))
    a,am,ai=load_arm(root,0,fixed)
    b,bm,bi=load_arm(root,1,fixed)
    assert am["bin_sha256"]==bm["bin_sha256"]
    assert {**am["env"],"LEANDIFF_RESIDUAL_RAW_FALLBACK":"1"}==bm["env"]
    both={i for i in fixed if a[i]["status"]==b[i]["status"]=="OK"}
    for i in both:
        for k in ("target_ast_nodes","residual_ast_nodes","target_stmt","residual_stmt","num_matchings","residual_ops"):
            assert a[i][k]==b[i][k],(i,k)
    diffs={k:{"gains":sorted(i for i in fixed if b[i][k] and not a[i][k]),
              "losses":sorted(i for i in fixed if a[i][k] and not b[i][k])}
           for k in ("proved_neg_T","in_domain","has_concrete_witness")}
    result=dict(fb0=metrics(a,fixed),fb1=metrics(b,fixed),paired0=metrics(a,both),paired1=metrics(b,both),
                setup_retries=[ai,bi],flags=am["env"],diffs=diffs,bin_sha256=am["bin_sha256"])
    print(json.dumps(result,indent=2))
    (root/"baseline.json").write_text(json.dumps(result,indent=2)+"\n")
