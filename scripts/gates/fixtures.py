"""Materialize reproducible, read-only inputs from a local LeanDiff v2 checkout."""
import csv, hashlib, json, sys
from pathlib import Path

base, out=map(Path,sys.argv[1:3])
arc=base/"results/archives/LeanDiff-v2-20261216"
root=arc/"snapshot"
inputs=root/"exp_b_residual_ablation/inputs/all_6_benchmarks_exact_683.jsonl"
assert hashlib.sha256(inputs.read_bytes()).hexdigest()=="c39a1eafd5299b306a695d33e5d1dc63d6f13d2e90d6e19469e7bbe52414f3cf"
out.mkdir(exist_ok=True,parents=True)

def read(p):
    return {r["sample_id"]:r for line in p.open() if line.strip() for r in [json.loads(line)]}
def emit(name,seq):
    (out/name).write_text("".join(json.dumps(x,ensure_ascii=False)+"\n" for x in seq))
fixed=read(inputs)
pilot={r["sample_id"] for r in csv.DictReader((root/"historical/LeanDiff-v3-683-audit/m1-pairs.csv").open()) if r["pilot84"]=="1"}
pilot_problems={fixed[i]["problem_id"] for i in pilot}
clean={i for i,r in fixed.items() if r["problem_id"] not in pilot_problems}
assert len(fixed)==683 and len(pilot)==84 and len(clean)==576
emit('cohorts.jsonl',(dict(sample_id=i,dev=i in pilot,nondev=i not in pilot,clean=i in clean) for i in fixed))
want="test_1262 test_0563 test_0530 test_0805 test_1145 test_0923 test_0486 0518 2401 0230 0647 0739 0677 Imo2003P1-2 orig_vs_ver_360".split()
ids=["frx_pair_formalrx_"+i if i.isdigit() else i for i in want]
emit("real15.jsonl",[fixed[i] for i in ids])
herstein=[r for r in fixed.values() if r["problem_id"]=="Herstein|exercise_2_7_7"]
assert len(herstein)==5 and any(r["sample_id"]=="test_0596" for r in herstein)
emit("herstein.jsonl",herstein)
or_id="frx_pair_formalrx_3741"
logic=[d[or_id] for p in (base/"leandiff_v2_evals/07_formalrx/shards").glob("in_*.jsonl") if or_id in (d:=read(p))]
assert len(logic)==1
emit("logical1.jsonl",logic)
x=read(root/"results/v2_tr_solver_566_v2/inputs/exported_566_v2.jsonl")
missing=sorted(r["sample_id"] for r in csv.DictReader((arc/"pairs.csv").open()) if r["missing_aux_context"]=="1")
assert len(missing)==11
jobs=[]
for i in missing:
    # The reference preamble defines the local symbols. Its theorem and proof are never elaborated here.
    defs,sep,_=fixed[i]["ref_stmt"].partition("\ntheorem ")
    assert sep and ":= sorry" not in defs
    src="namespace StatDiffRef\n"+defs+"\nend StatDiffRef\nnoncomputable section\n"
    for name,kind in zip("TSR",("target","simple","residual")):
        src+="abbrev Arm"+name+" : Prop :=\n  "+x[i][kind+"_stmt_full"].replace("\n","\n  ")+"\n"
    jobs.append(dict(id=i,header=x[i]["clean_header"],source=src))
emit("imo11.jsonl",jobs)
