"""Prepare only frozen, already accepted Haiku R refutations. No API or network."""
from pathlib import Path
import csv, json, re, sys, hashlib
src=Path(sys.argv[1])
out=Path(sys.argv[2])
matrix={r["sample_id"]:r for r in csv.DictReader((src/"pairs.csv").open())}
root=src/"snapshot/results/v2_tr_solver_566_v2"
exp=root/"E6_claude_haiku_5_5"
def records(path):
    return [json.loads(line) for line in path.open() if line.strip()]
def attempts(label):
    return {(r["sample_id"],r["arm"],r["attempt"]):r for r in records(exp/(label+"_attempts.jsonl"))}
responses=attempts("api")
checked=attempts("verify")
raw={r["sample_id"]:r for r in records(src/"snapshot/exp_b_residual_ablation/inputs/all_6_benchmarks_exact_683.jsonl")}
jobs=[]
for x in records(root/"inputs/exported_566_v2.jsonl"):
    i=x["sample_id"]
    if x["num_matchings"]!=1 or x["premise_only"] or "R_AND_CONGR" in x["residual_ops"] or matrix[i]["E6_R"]!="refute":continue
    keys=[k for k,v in checked.items() if k[:2]==(i,"R") and v["solved"] and v["refuted_T"]]
    assert len(keys)==1
    k=keys[0]
    code=responses[k]["extracted_code"]
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|run_cmd|initialize|elab|macro|extern|partial|set_option|IO|command_elab)\b|^\s*#",code,re.M),i
    assert set(checked[k]["axioms"])<={"propext","Classical.choice","Quot.sound"}
    def declaration(name,a):
        ps=x["level_params_"+a]
        return "abbrev "+name+(".{"+",".join(ps)+"}" if ps else "")+" : Prop :=\n  "+x[{"T":"target","R":"residual"}[a]+"_stmt_full"].replace("\n","\n  ")+"\n"
    setup=x["clean_header"]+"\nset_option warningAsError false\nset_option checkBinderAnnotations false\nset_option relaxedAutoImplicit false\nset_option maxHeartbeats 800000\nnoncomputable section\n"+x["aux_context"]+"\n"
    # Frozen verifier specializes polymorphic conjectures to level zero on a second attempt.
    # Only annotate the theorem type, never change the proof script.
    digest=hashlib.sha256(code.encode()).hexdigest()
    if checked[k]["used_univ_spec"] and x["level_params_R"]:
        zeros=",".join("0" for _ in x["level_params_R"])
        code=code.replace("theorem tr_solution : ¬ TRGoal := by","theorem tr_solution : ¬ TRGoal.{"+zeros+"} := by")
    if "StatDiffRef." in x["target_stmt_full"] and "namespace StatDiffRef" not in setup:
        defs=raw[i]["ref_stmt"].partition("\ntheorem ")[0]
        assert ":= sorry" not in defs
        opened=re.findall(r"^namespace (\w+)",defs,re.M)
        setup+="namespace StatDiffRef\n"+defs+"\n"+"".join("end "+v+"\n" for v in reversed(opened))+"end StatDiffRef\n"
    js=dict(id=i,problem_id=x["problem_id"],attempt=k[-1],source=setup+declaration("AuditTarget","T")+declaration("TRGoal","R")+code+"\n",spec=checked[k]["used_univ_spec"],sha256=digest)
    jobs.append(js)
assert len(jobs)==len({j["id"] for j in jobs})==150
out.write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in jobs))
