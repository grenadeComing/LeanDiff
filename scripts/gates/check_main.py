"""Offline smoke assertions. Run as python3 -B -m scripts.gates.check_main OUT PROJECT."""

import csv
import importlib.util
import json
import sys
from pathlib import Path

from scripts import report_v2 as report
from scripts.gates.main_smoke import CLOSED, FRX, MIX, PROFILES
from scripts.judge_v2 import build_prompt
from scripts.judge_v3 import build_evidence_arms
from tests.verify_report_v2 import check_record


def offline(event, args):
    if event.startswith(("socket.connect", "socket.getaddrinfo")):
        raise RuntimeError("Network access disabled during rendering")


def legacy(project, name):
    p = project / "scripts" / (name + ".py")
    spec = importlib.util.spec_from_file_location(name, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)  # No call to main, dataset generation or model functions.
    return mod


def inputs(project):
    def read(rel):
        return map(json.loads, (project / rel).open())

    old = "results/v2_downstream_formal/pnv_959/semanteq_pnv_test_verdicts_31947564.jsonl"
    se = {f"test_{int(r['id'].split(':')[2]):04d}": r for r in read(old)}
    beq = {r["sample_id"]: r for r in read("eval_archive/official_beq_plus_test_full.jsonl")}
    manifest = json.loads((project / "results/postfreeze_supplement/inputs/manifest_map.json").read_text())
    atp = {r["problem_id"]: r for r in read("results/postfreeze_supplement/atp_checkers/results.jsonl")}
    return se, beq, manifest["manifest"]["pnv_test"], atp


def prompts(m, inp, arms):
    # Preserve the original PNV and FormalRx task wording. MiniF2F and synthetic
    # cases test the evidence blocks and generic compare prompt only.
    sid = inp["sample_id"]
    a = m.clean_stmt(inp["ref_stmt"], "statementA")
    b = m.clean_stmt(inp["pred_stmt"], "statementB")
    ctx = "Lean context\n" + inp["header"].strip()
    if sid.startswith("test_"):
        lines = [
            m.PNV_INSTRUCTIONS,
            "Informal problem\n" + inp["nl_statement"].strip(),
            ctx,
            "Reference A\n" + a,
            "Candidate B\n" + b,
        ]
        end = m.PNV_END
    elif sid.startswith("frx_"):
        lines = [m.FRX_INSTRUCTIONS, ctx, "Statement A\n" + a, "Statement B\n" + b]
        end = m.FRX_END
    else:
        return {}
    return {k: "\n\n".join(lines + (["Tool evidence\n" + v] if v else []) + [end]) for k, v in arms.items()}


def rr(r):
    return report.normalize(r["structural_diff"]["residual"])


def validate(r):
    assert r.get("status", "OK") == "OK"
    check_record(r)
    n = report.normalize(r)
    certs = list(report.certificates(n))
    for c in certs:
        assert set(c["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}
        assert "addDeclCore" in c["proof_summary"]
    goal = n["structural_diff"]["residual"]
    if goal.get("target_kind") == "DOMAIN":
        assert report.domain_outcome(goal) in ("OPEN", "PROVED", "REFUTED")
        assert "not_iff" not in {
            k
            for b in report.report_blocks(r, ["residual", "difference"])
            for line in b.lines
            if isinstance(line, report.Fact)
            for k in line.keys
        }
    if "residual" in n:
        assert goal == n["residual"]
    return len(certs)


def flags(rows):
    default, on, off = (rows[k] for k in ("default", "on", "off"))
    expected_closed = {
        "closed_eq": "EQUIVALENT",
        "closed_divergent": "LEFT_TRUE_RIGHT_FALSE",
        "closed_false": "BOTH_FALSIFIED",
    }
    for i in CLOSED:
        assert all(group[i]["verdict"] == expected_closed[i] for group in (default, on, off))
        goal = rr(default[i])
        assert goal == rr(on[i]) == rr(off[i])
        assert goal["status"] == ("TRIVIAL_TRUE" if i == "closed_eq" else "NOT_APPLICABLE")
        assert not any(goal.get(k) for k in ("domain_report", "layer_certs", "target_kind", "exact_target_cert"))
    a, b = rr(default[FRX]), rr(off[FRX])
    assert default[FRX]["verdict"] == "BOTH_TRUE"
    assert a == rr(on[FRX])
    assert report.layer_cert(a, "refuted_A") and not report.layer_cert(b, "refuted_A")
    assert a["domain_report"]["a"] == "REFUTED" and b["domain_report"]["a"] == "OPEN"
    assert report.domain_outcome(a) == report.domain_outcome(b) == "OPEN"
    for i in (FRX, "test_1145"):
        x, y = rr(default[i]), rr(off[i])
        for key in (
            "status",
            "residual_stmt",
            "exact_target_cert",
            "exact_refute_cert",
            "sufficiency_cert",
            "refuted_target",
            "in_domain_sep_status",
            "winning_path",
            "lift_kind",
            "concrete_witness",
        ):
            assert x[key] == y[key], (i, key)
        for k in ("statement_truth", "logical_relation", "verdict"):
            assert default[i][k] == off[i][k]
    f = rr(off["test_1145"])
    assert report.layer_cert(f, "refuted_B") and report.layer_cert(f, "refuted_A")
    assert f["in_domain_sep_status"] == "CERTIFIED_SHARED_CONC_SEP"
    assert "fun x => -x" in f["concrete_witness"][0]["value"]
    assert report.domain_outcome(rr(default["test_1262"])) == "OPEN"
    for i, x in rows["basic"].items():
        assert rr(x)["status"] == "SPLIT_ONLY"
        assert report.domain_outcome(rr(x)) == ("OPEN" if i == MIX else "REFUTED")


def negative_controls(rows):
    """Corrupt fresh normalized copies only. No extra Lean runs or scored cases."""

    def drop(g, role):
        g["layer_certs"] = [c for c in g["layer_certs"] if c["cert_kind"] != role]

    cases = [
        ("default", "test_1145", lambda g: drop(g, "refuted_B")),
        ("default", "test_1145", lambda g: g.update(in_domain_sep_status="ONLY_NEG_A_DOMAIN_UNVERIFIED")),
        ("default", "test_1145", lambda g: g["exact_refute_cert"].update(theorem_type="False")),
        ("default", FRX, lambda g: g.update(exact_target_cert=None)),
        ("default", FRX, lambda g: g["sufficiency_cert"].update(cert_kind="residual_exact_domain")),
        ("default", "test_1262", lambda g: g["exact_target_cert"].update(axioms=["sorryAx"])),
        ("default", "test_1262", lambda g: drop(g, "B_iff_one_guard")),
        ("basic", MIX, lambda g: g.update(status="REDUCED")),
    ]
    for name, sid, mutate in cases:
        r = report.normalize(rows[name][sid])
        mutate(r["structural_diff"]["residual"])
        try:
            build_evidence_arms(r)
        except ValueError as exc:
            assert "guarded evidence" in str(exc)
        else:
            raise AssertionError(("accepted inconsistent record", name, sid))
    r = report.normalize(rows["default"][FRX])
    drop(r["structural_diff"]["residual"], "refuted_A")
    arms = build_evidence_arms(r)
    assert "Unrestricted agreement" not in arms["full"] and "Pending guarded" in arms["full_plus_open_R"]
    r = report.normalize(rows["default"]["frx_pair_formalrx_3895"])
    g = r["structural_diff"]["residual"]
    assert not g.get("concrete_witness")
    g["refute_witness"] = "UNVERIFIED_POINT"
    assert "UNVERIFIED_POINT" not in build_evidence_arms(r)["full"]
    return len(cases) + 2


def main(out, project, batch_only=False):
    sys.addaudithook(offline)
    pnv = legacy(project, "run_v2_pnv959_5models")
    formal = legacy(project, "run_v2_formal_downstream")
    existing = inputs(project)
    records, table, reports = {}, [], []
    direct = direct_certs = 0
    for name, (_, ids) in PROFILES.items():
        p = out / name
        source = {r["sample_id"]: r for r in map(json.loads, (p / "inputs.jsonl").open())}
        records[name] = rows = {r["sample_id"]: r for r in map(json.loads, (p / "batch.jsonl").open())}
        assert list(rows) == ids == list(source)
        for i, r in rows.items():
            certs = validate(r)
            goal = rr(r)
            d = goal.get("domain_report") or {}
            baseline = None
            if i.startswith("test_"):
                old, _ = pnv.build_all_arms(report, i, r, *existing)
                baseline = old["existing_tools"]
            else:
                old = formal.build_evidence_arms(report, r)
            arms = build_evidence_arms(r, existing_tools=baseline)
            changed = [k for k in old if arms[k] != old[k]]
            assert set(arms) == set(old) and not (set(changed) - {"full_plus_open_R"}), (i, changed)
            pending = arms["full"] != arms["full_plus_open_R"]
            expected = (
                goal.get("status") == "REDUCED"
                and d.get("b") == "OPEN"
                and d["residual_nodes"] < min(d["one_guard_nodes"], d["e_nodes"])
            )
            assert pending == expected and ("Pending guarded comparison" in arms["full_plus_open_R"]) == expected
            assert not any("Pending guarded" in v for k, v in arms.items() if k != "full_plus_open_R")
            if d.get("b") == "OPEN":
                assert "Residual\n" not in arms["full"]
            if d.get("b") == "REFUTED":
                assert "R is false" in arms["full"] and "only sufficient" not in arms["full"]
            if name == "basic" and i != MIX:
                assert "split into components" in arms["full"]
            if i == FRX:
                assert ("Unrestricted agreement" in arms["full"]) == (name != "off")
            if i == "test_1145":
                assert "fun x => -x" in arms["full"] and "fun x" not in arms["joint_diff_hidden"]
            if i == "test_1262":
                assert pending and "Nat.Prime" in arms["full_plus_open_R"]
            if goal.get("universe_specialized"):
                assert "universe level zero" in arms["full"]
            inp = source[i]
            generic = build_prompt(inp["ref_stmt"], inp["pred_stmt"], r, reference_side="A", header=inp["header"])
            if arms["full"]:
                assert arms["full"] in generic
            jobs = prompts(formal, inp, arms)
            for text in jobs.values():
                assert not any(
                    tok in text
                    for tok in ("dataset_correct", "error_location", "certKind", "kernelVerified", "sorry")
                )
            compare = not batch_only and name in ("default", "basic")
            if compare:
                cli = json.loads((p / (i + ".json")).read_text())
                direct_certs += validate(cli)
                one, batch = report.normalize(cli), report.normalize(r)
                for key in ("verdict", "statement_truth", "logical_relation", "structural_diff"):
                    assert one[key] == batch[key], (i, key)
                assert one["residual"] == goal, i
                assert build_evidence_arms(cli, existing_tools=baseline) == arms, i
                direct += 1
            table.append(
                dict(
                    profile=name,
                    id=i,
                    verdict=r["verdict"],
                    layout=goal["status"],
                    a=d.get("a"),
                    b=d.get("b"),
                    separation=goal.get("in_domain_sep_status"),
                    concrete=bool(goal.get("concrete_witness")),
                    level0=goal.get("universe_specialized"),
                    R=d.get("residual_nodes"),
                    one_guard=d.get("one_guard_nodes"),
                    E=d.get("e_nodes"),
                    open_R=pending,
                    arms=len(arms),
                    prompts=len(jobs),
                    cert_records=certs,
                    cli_checked=compare,
                )
            )
            reports.append(dict(profile=name, id=i, arms=arms, prompts=jobs, report=report.render(r)))
    flags(records)
    controls = negative_controls(records)
    with (out / "smoke.csv").open("w") as f:
        w = csv.DictWriter(f, fieldnames=table[0])
        w.writeheader()
        w.writerows(table)
    (out / "reports.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False) + "\n" for x in reports))
    summary = dict(
        unique=len(records["default"]),
        batch=len(table),
        compare=direct,
        negative_controls=controls,
        batch_certificate_records=sum(x["cert_records"] for x in table),
        compare_certificate_records=direct_certs,
        evidence_arms=sum(x["arms"] for x in table),
        offline_prompts=sum(x["prompts"] for x in table),
        split=sum(x["layout"] == "SPLIT_ONLY" for x in table),
        default_pending=[x["id"] for x in table if x["profile"] == "default" and x["open_R"]],
    )
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(summary)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), "--batch-only" in sys.argv[3:])
