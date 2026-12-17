"""Offline worksheet for a proposed future run. No network and no model client.

Arguments: path to project with read-only v2 results, output JSON, additional
Judge jobs per condition, additional Solver pairs (before cache reuse).
"""
from pathlib import Path
from datetime import datetime
from decimal import Decimal as D
import sys,json

# USD per million tokens. Standard provider tier, no cache discounts.
PRICES = {
    "gemma3_4b":(".05",".10"), "mistral_small_3_2_24b":(".075",".20"),
    "glm_4_7_flash":(".0605",".40"), "qwen2_5_72b":(".36",".40"), "deepseek_v3_2":(".26",".38"),
    "E1":(".26",".38"),"E2":(".26",".38"),"E4":(".40","1.75"),"E5":(".40","1.60"),
    "E6":(".05",".25"),"E3":(".09",".55")}
def price(name,i,o):
    x,y=map(D,PRICES[name])
    return (x*i+y*o)/10**6

def read(p):
    return json.loads(p.read_text())

def api(snapshot,j,s):
    result={}
    for name in PRICES:
        if name.startswith("E"):
            p,=snapshot.glob(f"v2_tr_solver_566_v2/{name}_*/api_attempts.jsonl")
            r=[x for x in map(json.loads,p.open()) if x.get("api_ok")]
            q,t,c=6*s,24576,16384
            n=len(r)
            cost="cost_usd"
        else:
            r=[read(p) for p in sorted(snapshot.glob(f"v2_pnv959_5models/meta_{name}_r*.json"))]
            assert len(r)==3
            q,t,c=14*j,4096,2048
            n=sum(x["total_unique"] for x in r)
            cost="reported_cost_usd"
        i,o=[sum(x[a] or 0 for x in r) for a in ("prompt_tokens","completion_tokens")]
        paid=sum(D(str(x[cost] or 0)) for x in r)
        result[name]=dict(v2_billed_requests=n,v2_input=i,v2_output=o,v2_usd=float(paid),
            unit_prices=PRICES[name],reprice_v2=float(price(name,i,o)),calls_cap=q,
            max_input=t,max_output=c,usd_cap=float(price(name,t*q,c*q)))
    for group in ("Judge","Solver","Optional"):
        chosen = [k for k in PRICES if ("Optional" if k=="E3" else "Solver" if k.startswith("E") else "Judge")==group]
        result[group]={k:sum(D(str(result[n][k])) for n in chosen) for k in
                       ["v2_billed_requests","v2_usd","reprice_v2","calls_cap","usd_cap"]}
    return result

def timings(project,snapshot):
    t={}
    v=project/"leandiff_v2_evals"
    meta=read(v/"00_replay_check/meta.json")
    t["00"]=(datetime.fromisoformat(meta["end_utc"].replace("Z","+00:00"))-
             datetime.fromisoformat(meta["start_utc"].replace("Z","+00:00"))).total_seconds()
    t["01_07"]=sum(read(p).get("wall_sec",0) for p in v.glob("0[1-7]*/*meta*.json"))
    t["ablation683"]=sum(read(p)["wall_sec"] for p in (project/"exp_b_residual_ablation").glob("outputs_683/meta*.json"))
    t["non_scalar"]=sum(read(p)["wall_sec"] for p in (project/"exp_c_nonscalar_ablation").glob("outputs/**/meta.json"))
    sec5=[]
    for d in project.glob("external_audit*"):
        for p in d.glob("outputs/**/meta.json"):
            if "_changed_pairs_7" in str(p) or "_7a2d40b_single_" in str(p):continue
            sec5.append((str(p.relative_to(project)),read(p)["wall_seconds"]))
    t["section5"]=sum(x[1] for x in sec5)
    t["section5_sources"]=sec5
    t["solver_serial_cpu_proxy"]=sum((r.get("prep_ms") or 0)+(r.get("verify_ms") or 0)
        for p in snapshot.glob("v2_tr_solver_566_v2/E*/verify_attempts.jsonl")
        if not p.parent.name.startswith("E3") for r in map(json.loads,p.open()))/1000
    return t

if __name__=="__main__":
    project,out=map(Path,sys.argv[1:3])
    j,s=map(int,sys.argv[3:5])
    snapshot=project/"results/archives/LeanDiff-v2-20261216/snapshot/results"
    data=dict(historical_seconds=timings(project,snapshot))
    for k,n,m in [("fixed",959,566),("increment",j,s),("total",959+j,566+s)]:
        a=data[k]=api(snapshot,n,m)
        print(k,n,m,[(t,a[t]["v2_usd"],a[t]["reprice_v2"],a[t]["usd_cap"]) for t in ("Judge","Solver","Optional")])
    print({k:round(v/3600,3) for k,v in data["historical_seconds"].items() if isinstance(v,(int,float))})
    out.write_text(json.dumps(data,indent=2,default=float)+"\n")
