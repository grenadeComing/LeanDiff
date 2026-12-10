import copy
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts.report_v2 import Block, Fact, Note, FOOTER, SECTIONS, normalize, read_records, render, report_blocks, verified
from scripts.judge_v2 import SYSTEM_PROMPT, build_prompt
from verify_report_v2 import check_record

C = {"certKind": "some_fact", "theoremType": "True", "kernelVerified": True}
NEG = dict(C, certKind="negated_residual_formula", theoremType="¬False")
W = {"certificate": C, "target": "ASSUMPTIONS", "holdsIn": "B", "failsIn": "A",
     "assignment": [{"var": "n", "type": "ℕ", "value": "0"}]}
MATCH = {"components": {"variableMap": [{"var_a": "n", "var_b": "k"}],
                         "separationWitnesses": [W], "aAssumptionsImplyB": "PROVED",
                         "bAssumptionsImplyA": "DISPROVED"}, "refutation_cert": C}
RR = {"status": "REDUCED", "targetKind": "CONTRACT", "exactness": "EXACT", "residualStmt": "False",
      "exactTargetCert": C, "sufficiencyCert": C, "exactRefuteCert": NEG, "refuted": True,
      "refuteStatus": "REFUTED_IN_DOMAIN", "refuteAssignments": [{"var": "n", "value": "0"}]}
PAIR = {"verdict": "BOTH_TRUE", "kernelCert": C,
        "statementTruth": {k: {"source": "standalone", "status": "PROVED_TRUE", "certificate": C} for k in ("left","right")},
        "logicalRelation": {"certificate": C, "aImpliesBByTruth": True, "bImpliesAByTruth": True,
                            "bImpliesACert": C},
        "structuralDiff": {"aligned": True, "alignmentsChecked": 1, "allAlignmentsComplete": True,
                           "correspondences": [MATCH], "residual": RR}}


def text(r, *sections, **kwargs):
    result = render(r, sections=sections, **kwargs)
    return result.removesuffix("\n\n" + FOOTER)


class ReportTest(unittest.TestCase):
    def test_coverage_selection_spelling_and_determinism(self):
        before = copy.deepcopy(PAIR)
        for sections in (SECTIONS, *[(x,) for x in SECTIONS]):
            for compact in (True, False):
                for verbose in (True, False):
                    for omit in (True, False):
                        cfg = dict(compact=compact, verbose=verbose, omit_empty=omit)
                        self.assertEqual(render(PAIR, sections, **cfg), render(normalize(PAIR), reversed(sections), **cfg))
        self.assertEqual(PAIR, before)
        self.assertEqual(render({}, []), "")
        with self.assertRaises(ValueError):
            render({}, ["other"])

    def test_verdict_preserves_whole_judgment_and_structural_fact(self):
        line = text(PAIR, "verdict")
        self.assertIn("A and B are both true", line)
        self.assertIn("Their premises differ", line)
        r = dict(PAIR, verdict="UNKNOWN", kernelCert=None)
        self.assertIn("Undecided as whole statements", text(r, "verdict"))
        self.assertNotIn("Undecided", text(r, "verdict", compact=True))
        self.assertNotIn("both true", text(r, "verdict", compact=True))

    def test_truth_falsity_vacuity_unknown_and_provenance(self):
        r = {"statementTruth": {"left": {"status": "REFUTED_FALSE", "certificate": C, "universeSpecialized": True,
                    "assignments": W["assignment"], "witness": "S₁ SECRET", "source": "derived_from_implication"},
                "right": {"status": "VACUOUS_TRUE", "vacuityCertificate": C}}}
        out = text(r, "truth")
        for label in ("derived from an implication", "n := 0", "universe specialization", "its premises cannot hold together"):
            self.assertIn(label, out)
        self.assertNotIn("SECRET", out)
        r["statementTruth"]["right"] = {"status": "OPEN"}
        self.assertIn("undecided (none found within budget)", text(r, "truth"))
        self.assertNotIn("undecided", text(r, "truth", compact=True))
        r["statementTruth"]["left"]["certificate"] = dict(C, kernelVerified=False)
        self.assertEqual(text(r, "truth", compact=True), "")

    def test_relation_merges_provenance_and_excludes_boolean_claims(self):
        out = text(PAIR, "relation")
        self.assertEqual(out.count("B → A"), 1)
        self.assertIn("No direct proof of A ↔ B was found (holds only trivially because both are true).", out)
        self.assertNotIn("trivially", text(PAIR, "relation", compact=True))
        r = copy.deepcopy(PAIR)
        r["logicalRelation"] = {"aImpliesBCert": C, "advisoryWarning": "The equivalence certificate compares the closed propositions."}
        self.assertIn("A → B proved", text(r, "relation"))
        self.assertIn("B → A open", text(r, "relation"))
        self.assertIn("comparison concerns A and B as whole statements", text(r, "relation"))
        self.assertNotIn("Caution", text(r, "relation", compact=True))
        r["logicalRelation"] = {"aImpliesB": "PROVED", "bImpliesA": "DISPROVED"}
        self.assertEqual(text(r, "relation", compact=True), "")
        self.assertEqual(text(r, "relation").splitlines()[1:], ["  A → B open.", "  B → A open."])
        r["logicalRelation"]["equivCert"] = C
        self.assertIn("direct proof", text(r, "relation"))

    def test_specialized_equivalence_and_implication(self):
        c = dict(C, certKind="one_way_level_specialized_imp")
        r = {"verdict": "IMPLIES_RIGHT_ONLY", "kernelCert": c, "levelSpecializedEquiv": True,
             "levelSpecializedEquivCert": C, "logicalRelation": {"bImpliesACert": c}}
        self.assertIn("universe-specialized premise", text(r, "verdict"))
        self.assertIn("at a universe specialization", text(r, "relation"))
        self.assertNotIn("No direct proof", text(r, "relation"))
        self.assertNotIn("only", text(r, "relation"))

    def test_partial_and_exhaustive_matching(self):
        r = copy.deepcopy(PAIR)
        s = r["structuralDiff"]
        s["residual"] = None
        s.update(correspondences=[MATCH, {}], alignmentsChecked=2, allAlignmentsComplete=False)
        for compact in (True, False):
            out = text(r, "difference", compact=compact)
            self.assertIn("under 1 of 2 ways of matching the variables", out)
            self.assertIn("undecided", out)
            self.assertIn("truncated", out)
            self.assertNotIn("DISPROVED", out)
        self.assertIn("DISPROVED", text(r, "difference", verbose=True))
        s.update(correspondences=[MATCH, MATCH], allAlignmentsComplete=True)
        self.assertIn("all 2 ways of matching", text(r, "difference"))
        self.assertEqual(text(r, "difference").count("Witness:"), 1)
        s["correspondences"] = [{"components": MATCH["components"] | {"separationWitnesses": []}}]
        self.assertEqual(text(r, "difference", compact=True), "")
        self.assertNotIn("proved", text(r, "difference").lower())

    def test_disjointness_is_not_a_separation(self):
        r = {"verdict": "UNKNOWN", "structural_diff": {"aligned": True, "correspondences": [
            {"relation": "DISJOINT_CONCLUSIONS", "relation_cert": C}]}}
        self.assertIn("disjoint", text(r, "difference"))
        self.assertNotIn("differ", text(r, "verdict").lower())
        self.assertNotIn("matching 1", text(r, "difference").lower())

    def test_residual_targets_witnesses_and_bridges(self):
        for kind, expected in (("CONTRACT","aligned premises and conclusions differ"),
                               ("CLOSED_IFF","A and B are not equivalent"),
                               ("LOGICAL","not pointwise equivalent")):
            rr = dict(RR, targetKind=kind)
            r = {"residual": rr}
            for compact in (False,True):
                out = text(r, "residual", compact=compact)
                self.assertIn(expected, out)
                self.assertIn("R: ", out)
                self.assertIn("n := 0", out)
            self.assertLess(out.index("R:"), out.index("exactly when"))
        rr = dict(RR, exactness="LOSSY", exactTargetCert=None)
        out = text({"residual": rr}, "residual")
        self.assertIn("R is false", out)
        self.assertIn("does not settle", out)
        self.assertNotIn("differ", out)
        self.assertNotIn("not equivalent", out)
        rr["exactRefuteCert"] = dict(NEG, theoremType="¬True")
        self.assertIn("R is open", text({"residual": rr}, "residual"))
        self.assertNotIn("R is false", text({"residual": rr}, "residual"))
        r = {"residual": dict(RR, refuteStatus="REFUTED_OFF_DOMAIN", refuted=False)}
        self.assertIn("off-domain, not counted as a refutation", text(r, "residual"))
        self.assertNotIn("differ", text(r, "residual"))
        rr = {"status":"TRIVIAL_TRUE","residualStmt":"True"}
        self.assertNotIn("True", text({"residual": rr}, "residual"))

    def test_structure_scope_and_decomposition(self):
        s = {"aligned": False, "observation": {"reason": "no_type_compatible_mapping", "enumeration_exhausted": False,
             "left": {"variables": [{"name": "n","type":"ℕ"}], "conclusion": "n = n"},
             "right": {"variables": [], "conclusion": "True"}}, "right_decomposition_kernel_checked": False}
        r = {"structural_diff":s}
        self.assertIn("none found within budget", text(r, "structure"))
        self.assertNotIn("no compatible matching exists", text(r, "structure"))
        s["observation"]["enumeration_exhausted"] = True
        out = text(r, "structure")
        for val in ("no compatible matching exists", "Instances", "Premises", "Conclusion", "A: ", "B: "):
            self.assertIn(val, out)
        self.assertIn("Structure (description, not a proof)", out)
        self.assertIn("kernel checking for B", text(r, "difference"))
        self.assertIn("kernel checking for B", out)
        self.assertEqual(text(r, "structure", compact=True), "")
        s["observation"]["reason"] = "alignment_not_attempted"
        self.assertIn("not attempted", text(r, "residual"))

    def test_lean_terms_and_verbose_isolation(self):
        r = copy.deepcopy(PAIR)
        r["structuralDiff"]["residual"]["residualStmt"] = 'left_inv 名 = "a  b"'
        out = text(r, "residual")
        for fragment in ("left_inv", '"a  b"', "名"):
            self.assertIn(fragment, out)
        self.assertNotIn("some_fact", text(r, "truth"))
        self.assertIn("some_fact", text(r, "truth", verbose=True))
        self.assertNotIn("left_inv", text(r, "truth", verbose=True))
        self.assertNotIn("some_fact", text(r, "truth", verbose=True, compact=True))

    def test_status_and_empty_modules(self):
        for status, word in (("PRED_COMPILE_ERROR","B failed"), ("REF_ENV_SKIPPED","environment for A"),
                             ("WATCHDOG_TIMEOUT_35M","timed out"), ("TIMEOUT_2S","timed out"),
                             ("CRASH_RC_-9","exited"), ("PROCESS_CRASHED","exited"), ("FUTURE_FAILURE","did not complete")):
            for key in SECTIONS:
                out = render({"status": status}, [key], compact=True)
                self.assertIn(word, out)
                self.assertEqual(len(out.splitlines()), 1)
                self.assertNotIn(FOOTER, out)
        for key in SECTIONS:
            self.assertTrue(text({}, key))
            self.assertEqual(text({}, key, compact=True), "")
            self.assertEqual(text({}, key, omit_empty=True), "")
        self.assertTrue(render(PAIR).endswith(FOOTER))
        self.assertTrue(render(PAIR,compact=True).endswith(FOOTER))

    def test_judge_excludes_open_and_off_domain_residuals_by_default(self):
        r = copy.deepcopy(PAIR)
        def prompt(**options):
            return build_prompt("p", "q", r, reference_side="B", **options)
        self.assertIn("Residual", prompt())
        rr = r["structuralDiff"]["residual"]
        rr.update(refuteStatus="REFUTED_OFF_DOMAIN",refuted=False)
        self.assertNotIn("Residual", prompt())
        self.assertIn("off-domain", prompt(sections=["residual"]))
        rr.update(refuteStatus=None,exactRefuteCert=None)
        self.assertNotIn("Residual", prompt())
        self.assertIn("R:", prompt(sections=["residual"]))
        self.assertIn("Statement 1 = B. Statement 2 = A.", prompt())
        self.assertNotIn("reference", render(r))
        self.assertNotIn("Recorded details", prompt())

    def test_component_certificates_respect_their_logical_scope(self):
        for kind, message in (("pointwise_equiv", "pointwise equivalent"),
                              ("contrapositive_equiv", "contrapositives"),
                              ("aligned_iff", "a proof of A ↔ B"),
                              ("contract_equiv", "premises and conclusions are equivalent")):
            row = {"structuralDiff": {"aligned": True, "alignmentsChecked": 1, "allAlignmentsComplete": True, "correspondences": [
                {"relation": "ALIGNED_EQUIVALENT", "relationCert": dict(C, certKind=kind)}]}}
            output = text(row, "difference", compact=True)
            self.assertIn(message, output)
            if kind != "contract_equiv":
                self.assertNotIn("premises and conclusions are equivalent", output)
        unconditional = dict(W, target="CONCLUSIONS_UNCONDITIONAL")
        row = {"structuralDiff": {"aligned": True, "allAlignmentsComplete": True,
              "correspondences": [MATCH, {"components": {"separationWitnesses": [unconditional]}}]}}
        self.assertIn("1 is undecided", text(row, "difference", compact=True))

    def test_v1_prompt_bytes_outside_evidence(self):
        frozen = (Path(__file__).parent / "fixtures" / "judge_v1_stat_diff_full.txt").read_text().removesuffix("\n")
        self.assertEqual(SYSTEM_PROMPT, "You are a Lean 4 and mathematics expert. Follow the user's instructions carefully.")
        for side, statements, mapping in (("A", (" True ", "False"), "Statement 1 = A. Statement 2 = B."),
                                          ("B", ("False", " True "), "Statement 1 = B. Statement 2 = A.")):
            with patch("scripts.judge_v2.render", return_value="NEW EVIDENCE"):
                prompt = build_prompt(*statements, {"header": " import Mathlib\nopen Set "}, reference_side=side)
            self.assertEqual(prompt, frozen.replace("[[EVIDENCE]]", mapping + "\nNEW EVIDENCE"))
        self.assertNotIn("Distinguish closed logical", prompt)

    def test_unlocalized_residual_and_module_agreement(self):
        row = copy.deepcopy(PAIR)
        row["structuralDiff"]["correspondences"] = []
        for config in ({}, {"compact": True}, {"omit_empty": True}):
            v, d, r = [text(row, section, **config) for section in ("verdict", "difference", "residual")]
            self.assertIn("A difference is certified (see Residual), not localized to premises or conclusions.", d)
            self.assertNotIn("no difference found", d)
            check_record(row)
        for status in ("REFUTED_OFF_DOMAIN", None):
            row["structuralDiff"]["residual"]["refuteStatus"] = status
            self.assertNotIn("A difference is certified", text(row, "difference"))

    def test_partial_counts_and_witness_text(self):
        row = copy.deepcopy(PAIR)
        row["structuralDiff"].update(residual=None, alignmentsChecked=3,
            correspondences=[MATCH, {"components": {"separationWitnesses": [dict(W, target="CONCLUSIONS_UNCONDITIONAL")]}}, {}])
        for config in ({}, {"compact": True}):
            v, d = (text(row, section, **config) for section in ("verdict", "difference"))
            self.assertNotIn("differ", v)
            self.assertIn("under 1 of 3 ways of matching the variables", d)
            self.assertIn("2 are undecided", d)
            self.assertIn("1 is undecided", d)
            self.assertNotIn("(one matching)", d)
            check_record(row)

    def test_fact_requires_a_verified_certificate_from_this_record(self):
        b = Block("Each statement")
        for proof in (None, {}, dict(normalize(C), kernel_verified=False)):
            with self.assertRaises(ValueError):
                b.claim("A is true.", proof)
        # A valid-looking certificate borrowed from another record also fails.
        b.claim("A is true.", normalize(C))
        with patch("scripts.report_v2.truth", return_value=b), self.assertRaises(ValueError):
            report_blocks(PAIR, ["truth"])
        with patch("scripts.report_v2.truth", return_value=Block("Each statement", [Fact("A is true.", ())])), self.assertRaises(ValueError):
            report_blocks(PAIR, ["truth"])

        def revoke(value):
            if isinstance(value, dict):
                for k, v in value.items():
                    if k == "kernelVerified":
                        value[k] = False
                    else:
                        revoke(v)
            elif isinstance(value, list):
                for item in value:
                    revoke(item)
        row = copy.deepcopy(PAIR)
        revoke(row)
        self.assertTrue(all(isinstance(n, Note) for b in report_blocks(row) for n in b.lines))
        self.assertEqual(render(row, compact=True), "")
        expected = {
            "verdict": ["Undecided as whole statements."],
            "truth": ["A  undecided (none found within budget)", "B  undecided (none found within budget)"],
            "relation": ["A → B open.", "B → A open."],
            "residual": ["R is open."],
        }
        for section, notes in expected.items():
            block, = report_blocks(row, [section])
            self.assertEqual([n.text for n in block.lines], notes)
        row["logicalRelation"]["certificate"] = C  # A relation proof alone cannot establish two truths.
        self.assertEqual(text(row, "verdict", compact=True), "")
        check_record(PAIR)

    def test_compact_prefers_details_and_the_same_typed_witness(self):
        row = copy.deepcopy(PAIR)
        row["structuralDiff"]["residual"]["refuteAssignments"] = W["assignment"]
        summary = render(row, compact=True)
        for title in ("Verdict:", "Residual", "Structure", "trivially"):
            self.assertNotIn(title, summary)
        self.assertIn("Witness:", summary)
        self.assertIn("Residual", text(row, "residual", compact=True))
        self.assertNotIn("Residual", build_prompt("p","q",row,reference_side="A"))
        row["structuralDiff"]["residual"]["refuteAssignments"] = [{"var":"k","type":"ℕ","value":"0"}]
        self.assertIn("Residual", render(row, compact=True))
        self.assertNotIn("Structure", render(row))
        self.assertIn("Not applicable", text(row, "structure"))
        self.assertIn("Verdict:", text(row, "verdict", compact=True))
        self.assertEqual(render(row).count(FOOTER), 1)

    def test_direct_equivalence_and_unproved_directions_are_not_repeated(self):
        r = copy.deepcopy(PAIR)
        r["logicalRelation"].update(equivCert=C, aImpliesBCert=C)
        self.assertEqual(text(r, "relation").splitlines(), ["Relation", "  A ↔ B has a direct proof."])
        del r["logicalRelation"]["equivCert"]
        r["logicalRelation"] = {"aImpliesBCert":C}
        for expected in ("A → B proved.", "B → A open."):
            self.assertIn(expected, text(r,"relation"))
        self.assertNotIn("No direct proof", text(r,"relation"))
        self.assertNotIn("R is sufficient", text(r,"residual"))

    def test_empty_evidence_uses_raw_v1_task(self):
        golden = (Path(__file__).parent / "fixtures" / "judge_v1_stat_diff_full.txt").read_text().rstrip("\n")
        raw = golden.replace("Below is the output of an automated Lean comparison tool.\n\n[[EVIDENCE]]\n\n", "")
        for row in ({}, {"status":"PROCESS_CRASHED"}, {"verdict":"UNKNOWN","hasCert":False}):
            self.assertEqual(build_prompt("True","False",row,reference_side="A",header="import Mathlib\nopen Set"), raw)
        self.assertNotIn("automated Lean comparison tool", build_prompt("p","q",PAIR,reference_side="B",sections=["structure"]))

    def test_real_kernel_residual_fixtures(self):
        fixtures = Path(__file__).parent / "fixtures" / "residual_report_examples.json"
        cases = json.loads(fixtures.read_text())
        for mode in ({}, {"compact": True}, {"verbose": True}):
            self.assertIn("A and B are not equivalent", text(cases["whole"], "residual", **mode))
            out = text(cases["sufficient"], "residual", **mode)
            self.assertIn("does not settle A ↔ B", out)
            self.assertNotIn("not equivalent", out)
            self.assertNotIn("differ", out)
        bad = copy.deepcopy(cases["sufficient"])
        bad["structural_diff"]["residual"]["exactRefuteCert"]["theoremType"] = "¬True"
        self.assertNotIn("Residual", build_prompt("True", "True", bad, reference_side="A"))

    def test_cli_and_streaming(self):
        self.assertEqual(len(list(read_records(io.StringIO('{"status": "X"}\n{"status": "Y"}\n')))),2)
        self.assertEqual(list(read_records(io.StringIO(json.dumps(PAIR, indent=2)))),[PAIR])
        tool = Path(__file__).resolve().parents[1] / "scripts/report_v2.py"
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp) / "stat-diff"
            binary.write_text("#!/bin/sh\ntest \"$2\" = --json || exit 8\ntest \"$3\" = fail && exit 7\necho '{}'\n")
            binary.chmod(0o755)
            cmd = [sys.executable, str(tool), "--sections", "verdict", "compare", "--bin", str(binary)]
            result = subprocess.run(cmd+["p","q"], text=True, capture_output=True,check=True)
            self.assertEqual(result.stdout.strip(), render({}, ["verdict"]))
            self.assertEqual(subprocess.run(cmd+["fail","q"]).returncode,7)
