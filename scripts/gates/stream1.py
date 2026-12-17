"""Run paired residual shards only after their verified proof packets are available.

Both arms share a frozen initial ID set. A shard with late rows runs the ready
subset first, then processes its remaining rows after the corresponding packet
writers report success. Waiting for a packet is outside the measured solve.
The binary, flags, per-ID watchdog and original input remain unchanged.
"""
import json
import pathlib
import sys
import time
import controlled

run_original=controlled.run_shard

def complete(folder):
    seen=set()
    for path in folder.glob("shard_*_out.jsonl"):
        for s in path.read_text().splitlines():
            if not s.endswith("}"): continue
            row=json.loads(s)
            if row["status"]=="OK":seen.add(row["sample_id"])
    return seen

def main():
    root=pathlib.Path(sys.argv.pop(1)).resolve()
    folder=root/"evidence"/"shards_evidence"
    start=root/"initial-ready.json"
    if sys.argv[1:]==["--snapshot"]:
        ready=sorted(complete(folder))
        assert ready
        with start.open("x") as f: json.dump(ready,f)
        print("initial verified subset",len(ready),flush=True)
        return 0
    initial=set(json.loads(start.read_text()))
    def run_shard(idx,shard_rows,arm,repo,binary,work,*budgets):
        first=[r for r in shard_rows if r[0] in initial]
        tail=[r for r in shard_rows if r[0] not in initial]
        order=work/f"shard_{idx:02d}_order.json"
        sequence=[[i for i,_ in group] for group in (first,tail)]
        if order.exists():assert json.loads(order.read_text())==sequence
        order.write_text(json.dumps(sequence))
        if first: out=run_original(idx,first,arm,repo,binary,work,*budgets)
        if tail:
            deadline=time.monotonic()+3600
            while not set(sequence[1])<=complete(folder):
                if time.monotonic()>deadline: raise RuntimeError("verified evidence missing")
                time.sleep(5)
            out=run_original(idx,tail,arm,repo,binary,work,*budgets)
        return out
    controlled.run_shard=run_shard
    return controlled.main()

if __name__=="__main__":
    sys.exit(main())
