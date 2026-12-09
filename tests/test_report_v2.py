import copy
import io
import json
import subprocess
import sys
import tempfile
from pathlib import Path
import unittest

from scripts.judge_v2 import build_prompt
from scripts.report_v2 import CHECKED, DESCRIPTION, SECTIONS, normalize, read_records, render


CERT = {"kernelVerified": True, "certKind": "example_proof", "theoremType": "True"}
BINDING = {"var": "n", "value": "0", "type": "ℕ"}
WITNESS = {"target": "ASSUMPTIONS", "holdsIn": "A", "failsIn": "B",
           "assignment": [BINDING], "certificate": CERT}
EXAMPLE = {
    "verdict": "RIGHT_FALSIFIED", "kernelCert": CERT,
    "statementTruth": {
        "left": {"status": "OPEN"},
        "right": {"status": "REFUTED_FALSE", "certificate": CERT, "universeSpecialized": True,
                  "source": "standalone", "witness": "S₂ = misleading", "assignments": [BINDING]}},
    "logicalRelation": {"aImpliesB": "PROVED", "aImpliesBCert": CERT,
                        "bImpliesA": "PROVED_TRIVIALLY", "bImpliesAByTruth": True},
    "structuralDiff": {
        "aligned": True, "alignmentsChecked": 1, "allAlignmentsComplete": False,
        "leftDecompositionKernelChecked": False,
        "correspondences": [{"components": {"variableMap": [{"var_a": "n", "var_b": "k"}],
                                            "separationWitnesses": [WITNESS]}}],
        "residual": {"status": "REDUCED", "targetKind": "CONTRACT", "residualStmt": "x.left_inv",
                     "sufficiencyCert": CERT, "exactTargetCert": CERT, "refuteStatus": "REFUTED_OFF_DOMAIN",
                     "exactRefuteCert": CERT, "refuteAssignments": [BINDING]}}}


def only(record, *names, **options):
    return render(record, sections=names, **options)


class ReportTest(unittest.TestCase):
    def test_normalization_determinism_and_no_mutation(self):
        before = copy.deepcopy(EXAMPLE)
        for section in SECTIONS:
            for verbose in (True, False):
                for omit in (True, False):
                    opts = dict(verbose=verbose, omit_empty=omit)
                    self.assertEqual(only(EXAMPLE, section, **opts), only(normalize(EXAMPLE), section, **opts))
        self.assertEqual(EXAMPLE, before)
        self.assertEqual(render(EXAMPLE), render(EXAMPLE, reversed(SECTIONS)))
        self.assertEqual(render(EXAMPLE, []), "")
        with self.assertRaises(ValueError):
            only(EXAMPLE, "guess")

    def test_verdict(self):
        self.assertIn("B is false", only(EXAMPLE, "verdict"))
        self.assertIn("universe-specialized", only(EXAMPLE, "verdict"))
        self.assertNotIn(CHECKED, only({"verdict": "EQUIVALENT"}, "verdict"))
        self.assertIn("undecided", only({"verdict": "UNKNOWN"}, "verdict"))
        conflict = {"verdict": "EQUIVALENT", "kernel_cert": {"kernel_verified": False}, "has_cert": True}
        self.assertNotIn(CHECKED, only(conflict, "verdict"))
        self.assertIn("A → B proved; B → A open", only({"verdict": "IMPLIES_LEFT_ONLY", "has_cert": True}, "verdict"))

    def test_truth(self):
        out = only(EXAMPLE, "truth")
        self.assertIn("A: undecided (none found within budget)", out)
        self.assertIn("B: false at the certified universe specialization", out)
        self.assertIn("n := 0", out)
        self.assertNotIn("misleading", out)
        r = {"statement_truth": {"left": {"status": "VACUOUS_TRUE", "has_cert": True},
                                 "right": {"status": "REFUTED_FALSE", "has_cert": True,
                                           "source": "derived_from_implication"}}}
        self.assertIn("premises cannot hold together", only(r, "truth"))
        self.assertIn("derived from an implication", only(r, "truth"))
        self.assertIn("no concrete assignment", only(r, "truth"))
        self.assertNotIn("counterexample:", only(r, "truth"))

    def test_relation(self):
        out = only(EXAMPLE, "relation")
        self.assertIn("A → B proved", out)
        self.assertIn("B → A holds trivially because B is false", out)
        self.assertIn("No direct proof", out)
        r = {"logical_relation": {"advisory_warning": "An aligned clause was dropped.", "equiv_cert": CERT,
                                  "a_implies_b_by_truth": True, "b_implies_a_by_truth": True},
             "statement_truth": {k: {"status": "PROVED_TRUE", "has_cert": True} for k in ("left", "right")}}
        self.assertIn("A ↔ B proved directly", only(r, "relation"))
        self.assertEqual(only(r, "relation").count("holds trivially because both are true"), 2)
        self.assertIn("clause was dropped", only(r, "relation"))
        r["logical_relation"] = {"a_implies_b": "UNPROVED", "b_implies_a": "UNPROVED"}
        self.assertNotIn(CHECKED, only(r, "relation"))
        self.assertIn("open", only(r, "relation"))

    def test_universe_scope_is_local_to_each_proof(self):
        cert = dict(CERT, certKind="one_way_level_specialized_imp")
        r = {"verdict": "IMPLIES_RIGHT_ONLY", "kernelCert": cert, "levelSpecializedEquiv": True,
             "levelSpecializedEquivCert": CERT,
             "logicalRelation": {"bImpliesACert": cert, "bImpliesA": "PROVED"}}
        self.assertIn("universe-specialized premise", only(r, "verdict"))
        out = only(r, "relation")
        self.assertIn("B → A proved with a universe-specialized premise", out)
        self.assertIn("A ↔ B proved at a universe specialization", out)
        self.assertNotIn("A ↔ B proved directly", out)

    def test_difference(self):
        out = only(EXAMPLE, "difference")
        self.assertIn("matching search truncated at its budget", next(line for line in out.splitlines() if "Separation witness" in line))
        self.assertIn("decomposition did not pass", out)
        self.assertIn("holds in A, fails in B", out)
        self.assertNotIn("Matching 1 is refuted", out)
        unproved = {"structural_diff": {"aligned": True, "correspondences": [{"components": {}}]}}
        self.assertIn("undecided", only(unproved, "difference"))
        r = copy.deepcopy(EXAMPLE)
        r["structuralDiff"]["correspondences"][0]["components"]["separationWitnesses"][0]["certificate"] = None
        self.assertNotIn("Separation witness", only(r, "difference"))
        self.assertEqual(only(r, "difference", omit_empty=True), "")

    def test_residual(self):
        out = only(EXAMPLE, "residual")
        for expected in ("R is exact for equivalence of the aligned premises", "sufficient for A ↔ B",
                         "off-domain, not counted as a refutation", "x.left_inv"):
            self.assertIn(expected, out)
        r = copy.deepcopy(EXAMPLE)
        rr = r["structuralDiff"]["residual"]
        rr.update(refuteStatus="REFUTED_IN_DOMAIN", exactTargetCert=None)
        self.assertNotIn("R is exact", only(r, "residual"))
        self.assertIn("(in-domain)", only(r, "residual"))
        rr["exactRefuteCert"] = None
        self.assertNotIn("R is false", only(r, "residual"))
        self.assertIn("Refutation undecided", only(r, "residual"))
        for status, text in (("TRIVIAL_TRUE", "True"), ("UNREDUCED", "no smaller"), ("NOT_APPLICABLE", "Not applicable")):
            rr["status"] = status
            self.assertIn(text, only(r, "residual"))

    def test_unaligned_structure_and_missing_search(self):
        r = {"structural_diff": {"aligned": False, "observation": {"reason": "object_variable_count_mismatch",
             "enumeration_exhausted": True, "left": {"variables": [{"name": "a", "type": "α"}],
             "instances": [], "premises": [], "conclusion": "a = a"},
             "right": {"variables": [], "instances": [], "premises": [], "conclusion": "False"}},
             "right_decomposition_kernel_checked": False}}
        out = only(r, "structure")
        self.assertIn("All matchings checked", out)
        self.assertIn("A: 1, B: 0", out)
        self.assertIn("B instances: none", out)
        self.assertIn("B: decomposition did not pass", out)
        self.assertLess(out.index("A conclusion:"), out.index("B variables:"))
        for section in ("difference", "residual"):
            self.assertIn("could not be aligned", only(r, section))
        self.assertIn("statements were aligned", only(EXAMPLE, "structure"))
        r["structural_diff"]["observation"].update(reason="alignment_not_attempted", enumeration_exhausted=None)
        self.assertIn("not attempted", only(r, "residual"))
        self.assertNotIn("All matchings checked", only(r, "structure"))
        self.assertEqual(only(r, "structure", omit_empty=True), "")

    def test_unavailable_and_input_status(self):
        for section in SECTIONS:
            with self.subTest(section=section):
                self.assertTrue(only({}, section))
                self.assertNotIn(CHECKED, only({}, section))
                self.assertEqual(only({}, section, omit_empty=True), "")
                self.assertIn("no result available", only({"status": "PRED_COMPILE_ERROR"}, section))
        for status, phrase in (("PRED_COMPILE_ERROR", "B failed"), ("REF_ENV_SKIPPED", "environment for A"),
                               ("WATCHDOG_TIMEOUT_35M", "timed out"), ("TIMEOUT_2S", "timed out"),
                               ("CRASH_RC_-9", "exited"), ("PROCESS_CRASHED", "exited"), ("NEW_CODE", "did not complete")):
            out = render({"status": status, "explanation": "hidden"}, omit_empty=True)
            self.assertIn(phrase, out)
            self.assertEqual(len(out.splitlines()), 1)
            self.assertNotIn(status, out)
            self.assertNotIn(CHECKED, out)

    def test_opaque_lean_terms_keep_identifiers_and_literal_whitespace(self):
        r = copy.deepcopy(EXAMPLE)
        value = 'left_inv 名 = "a  b"'
        r["structuralDiff"]["residual"]["residualStmt"] = value
        text = only(r, "residual")
        self.assertIn('left_inv', text)
        self.assertIn('"a  b"', text)
        self.assertIn(r"\u540d", text)
        self.assertNotIn("名", text)
        self.assertEqual(r["structuralDiff"]["residual"]["residualStmt"], value)

    def test_verbose_and_selection(self):
        self.assertNotIn("example_proof", render(EXAMPLE))
        self.assertIn("example_proof", only(EXAMPLE, "truth", verbose=True))
        self.assertIn("theorem_type", only(EXAMPLE, "truth", verbose=True))
        self.assertNotIn("x.left_inv", only(EXAMPLE, "truth", verbose=True))
        self.assertNotIn("Each statement", only(EXAMPLE, "residual"))
        self.assertNotIn("Structure", render(EXAMPLE, omit_empty=True))
        self.assertIn(DESCRIPTION, only(EXAMPLE, "structure"))

    def test_compare_wrapper_reads_actual_json_and_propagates_failure(self):
        tool = Path(__file__).resolve().parents[1] / "scripts/report_v2.py"
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp) / "stat-diff"
            binary.write_text("#!/bin/sh\n"
                              'test "$1" = compare && test "$2" = --json || exit 8\n'
                              'test "$3" = fail && exit 7\n'
                              "echo '{}'\n")
            binary.chmod(0o755)
            command = [sys.executable, str(tool), "--sections", "verdict", "compare", "--bin", str(binary)]
            out = subprocess.run(command + ["p", "q"], text=True, capture_output=True)
            self.assertEqual(out.returncode, 0, out.stderr)
            self.assertEqual(out.stdout.strip(), only({"verdict": "UNKNOWN"}, "verdict"))
            self.assertEqual(subprocess.run(command + ["fail", "q"]).returncode, 7)

    def test_judge_and_io(self):
        rows = list(read_records(io.StringIO('{"verdict":"UNKNOWN"}\n{"status":"TIMEOUT_1S"}\n')))
        self.assertEqual(len(rows), 2)
        self.assertEqual(list(read_records(io.StringIO(json.dumps(EXAMPLE, indent=2)))), [EXAMPLE])
        r = dict(EXAMPLE, dataset_correct=False, explanation="SECRET", witnesses=["SECRET"])
        p = build_prompt("p", "q", r, reference_side="B", sections=("truth",))
        self.assertIn("B is the reference", p)
        self.assertIn(only(r, "truth", omit_empty=True), p)
        self.assertNotIn("reference", only(r, "truth"))
        self.assertNotIn("SECRET", p)
        self.assertNotIn("Residual", p)
        with self.assertRaises(ValueError):
            build_prompt("p", "q", r, reference_side="C")
