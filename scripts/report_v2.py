"""English presentation of frozen-v2 evidence. The input record is read-only."""
import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

SECTIONS = ("verdict", "truth", "relation", "difference", "residual", "structure")
CHECKED = "[kernel-checked]"
DESCRIPTION = "[description, not a proof]"
SIDES = (("left", "A"), ("right", "B"))
OPEN = "undecided (none found within budget)"


def snake_key(key):
    key = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", key)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", key).lower()


def normalize(value):
    """Normalize JSON object keys, never identifiers or string values."""
    if isinstance(value, list):
        return [normalize(item) for item in value]
    if not isinstance(value, dict):
        return value
    return {snake_key(key): normalize(item) for key, item in value.items()}


def verified(cert):
    return isinstance(cert, dict) and cert.get("kernel_verified") is True


def has_evidence(record, cert_key, presence_key):
    # The batch projection sometimes exports just a checked-certificate presence bit.
    cert = record.get(cert_key)
    if cert is not None:
        return verified(cert)
    return record.get(presence_key) is True


def code(value):
    # Fold pretty-printer line breaks in math, but preserve literal and quoted-name whitespace.
    text = str(value)
    if not any(marker in text for marker in ('"', "«", "--", "/-")):
        text = re.sub(r"\n[ \t]*", " ", text)
    text = re.sub(r"[\u3400-\u9fff]", lambda m: f"\\u{ord(m[0]):04x}", text)
    ticks = chr(96) * (1 + max((len(x) for x in re.findall(chr(96) + "+", text)), default=0))
    padding = " " if text.startswith(chr(96)) or text.endswith(chr(96)) else ""
    return ticks + padding + text + padding + ticks


def prose(value):
    text = str(value or "").replace("S₁", "A").replace("S₂", "B")
    text = re.sub(r"\b(left|reference)\b", "A", text, flags=re.I)
    text = re.sub(r"\b(right|candidate)\b", "B", text, flags=re.I)
    text = re.sub(r"\[pass2[^]]*\]", "", text, flags=re.I)
    if re.search(r"[\u3400-\u9fff]|\b[A-Z]{2,}_[A-Z_]+\b", text):
        return ""
    return " ".join(text.split())


def assignment(items, label=None):
    pairs = [code(f"{x['var']} := {x['value']}") for x in items or []
             if x.get("var") and x.get("value") is not None]
    if pairs:
        return ", ".join(pairs)
    # Some older projections retain just an assignment label. Do not echo narratives.
    fallback = prose(label)
    if re.match(r"^[\w'.«»]+\s*:=", fallback):
        return code(fallback)
    return ""


@dataclass
class Block:
    title: str
    lines: list = field(default_factory=list)
    evidence: bool = False
    details: dict = field(default_factory=dict)

    search_scope: str = "search exhaustion unreported"

    def fact(self, text, origin="found directly", scope=None):
        coverage = scope or self.search_scope
        self.lines.append(f"{text}  {CHECKED}  ({origin}; {coverage})")
        self.evidence = True

    def note(self, text):
        self.lines.append(f"{text}  {DESCRIPTION}")

    def format(self, verbose):
        lines = list(self.lines)
        if verbose and self.details:
            lines.append("Recorded fields (normalized keys; original certificate text):")
            lines.append(json.dumps(self.details, ensure_ascii=False, sort_keys=True, indent=2))
        if self.title == "Verdict":
            return "Verdict: " + "\n".join(lines)
        return self.title + "\n" + "\n".join("  " + line for line in lines)


def sides(r):
    truth = r.get("statement_truth") or {}
    return [truth.get(key) or {} for key, _ in SIDES]


def attested(side):
    return has_evidence(side, "certificate", "has_cert")


def specialization(r):
    scoped = [name for side, (_, name) in zip(sides(r), SIDES) if side.get("universe_specialized")]
    return " (universe-specialized evidence for " + " and ".join(scoped) + ")" if scoped else ""


def origin(side):
    return {"derived_from_implication": "derived from an implication",
            "whole_statement": "found directly in a whole-statement certificate",
            "standalone": "found directly", "vacuity": "found directly"}.get(
                side.get("source"), "provenance unreported")


VERDICTS = {
    "EQUIVALENT": "A ↔ B proved",
    "LEFT_TRUE_RIGHT_FALSE": "A is true and B is false",
    "RIGHT_TRUE_LEFT_FALSE": "A is false and B is true",
    "BOTH_DIRECTIONS_PROVED": "A → B and B → A proved within their respective universe scopes",
    "BOTH_TRUE": "both statements are true", "BOTH_FALSIFIED": "both statements are false",
    "LEFT_FALSIFIED": "A is false", "RIGHT_FALSIFIED": "B is false",
    "VACUOUS_LEFT": "A is vacuously true", "VACUOUS_RIGHT": "B is vacuously true",
    "VACUOUS_BOTH": "both statements are vacuously true",
    "IMPLIES_LEFT_ONLY": "A → B proved; B → A open",
    "IMPLIES_RIGHT_ONLY": "B → A proved; A → B open",
}


def verdict(r):
    b = Block("Verdict")
    tag = r.get("verdict")
    kernel = r.get("kernel_cert") or {}
    b.details = {"verdict": tag, "method": r.get("method"),
                 "cert_kind": kernel.get("cert_kind") or r.get("cert_kind")}
    logical = r.get("logical_relation") or {}
    if logical.get("certificate") and has_evidence(r, "kernel_cert", "has_cert"):
        b.details["logical_summary_certificate"] = logical["certificate"]
        if kernel and kernel.get("theorem_type") != logical["certificate"].get("theorem_type"):
            b.details["verdict_certificate"] = kernel
    elif kernel:
        b.details["verdict_certificate"] = kernel
    if tag not in VERDICTS or not has_evidence(r, "kernel_cert", "has_cert"):
        b.note("undecided (no whole-statement verdict certified within budget)")
        return b
    a, other = sides(r)
    provenance = "found directly"
    if tag in ("LEFT_FALSIFIED", "RIGHT_FALSIFIED"):
        provenance = origin(a if tag.startswith("LEFT") else other)
    elif tag in ("BOTH_TRUE", "BOTH_FALSIFIED", "LEFT_TRUE_RIGHT_FALSE", "RIGHT_TRUE_LEFT_FALSE"):
        provenance = ", ".join(name + " " + origin(side) for (_, name), side in zip(SIDES, (a, other)))
    scope = specialization(r) if tag in ("BOTH_FALSIFIED", "LEFT_TRUE_RIGHT_FALSE",
                                         "RIGHT_TRUE_LEFT_FALSE", "LEFT_FALSIFIED", "RIGHT_FALSIFIED") else ""
    if tag in ("IMPLIES_LEFT_ONLY", "IMPLIES_RIGHT_ONLY"):
        kind = (r.get("kernel_cert") or {}).get("cert_kind") or r.get("cert_kind")
        direction = "A → B" if tag == "IMPLIES_LEFT_ONLY" else "B → A"
        premise_scope = " (universe-specialized premise)" if kind == "one_way_level_specialized_imp" else ""
        provenance = f"found directly for {direction}{premise_scope}; no reverse proof found within budget"
    b.fact(VERDICTS[tag] + scope, provenance)
    return b


def truth(r):
    b = Block("Each statement")
    b.details = r.get("statement_truth") or {}
    for i, (side, (_, name)) in enumerate(zip(sides(r), SIDES), 1):
        status = side.get("status")
        if not attested(side) or status not in ("VACUOUS_TRUE", "PROVED_TRUE", "REFUTED_FALSE"):
            b.note(f"{name}: {OPEN}" if side else f"{name}: undecided (truth evidence unavailable)")
            continue
        text = {"VACUOUS_TRUE": "vacuously true (the premises cannot hold together)",
                "PROVED_TRUE": "true", "REFUTED_FALSE": "false"}[status]
        if side.get("universe_specialized"):
            text += " at the certified universe specialization"
        if status == "REFUTED_FALSE":
            value = assignment(side.get("assignments"), side.get("witness") or r.get(f"s{i}_refute_witness"))
            text += "; counterexample: " + value if value else "; no concrete assignment recorded"
        method = origin(side)
        scope = "no further search needed for this inference" if method == "derived from an implication" else None
        b.fact(f"{name}: {text}", method, scope)
    return b


def relation(r):
    l = r.get("logical_relation") or {}
    b = Block("Relation", details=dict(l))
    if not l:
        b.note("Undecided: logical relation evidence unavailable.")
        return b
    a, other = sides(r)
    states = [s.get("status") if attested(s) else None for s in (a, other)]
    true = {"PROVED_TRUE", "VACUOUS_TRUE"}
    for key, arrow, src, dst, names in (("a_implies_b", "A → B", 0, 1, ("A", "B")),
                                        ("b_implies_a", "B → A", 1, 0, ("B", "A"))):
        direct = verified(l.get(key + "_cert"))
        trivial = l.get(key + "_by_truth") is True
        because = ""
        if trivial:
            if all(x in true for x in states):
                because = "both are true"
            elif states == ["REFUTED_FALSE"] * 2:
                because = "both are false"
            elif states[src] == "REFUTED_FALSE":
                because = names[0] + " is false"
            elif states[dst] in true:
                because = names[1] + " is true"
        if direct:
            scope = " within its certified universe scope" if r.get("verdict") == "BOTH_DIRECTIONS_PROVED" else ""
            if l[key + "_cert"].get("cert_kind") == "one_way_level_specialized_imp":
                scope = " with a universe-specialized premise"
            b.fact(arrow + " proved" + scope)
        if because:
            scope = specialization(r)
            qualifier = " as a statement about universal validity" if scope else ""
            b.fact(arrow + " holds trivially because " + because + qualifier + scope, "from checked truth values",
                   "no further search needed")
        if l.get(key) == "DISPROVED" and states[src] in true and states[dst] == "REFUTED_FALSE":
            b.fact(arrow + " disproved" + specialization(r), "from checked truth values", "no further search needed")
        elif not (direct or because):
            b.note(arrow + " open (no proof found within budget)")
    restricted = r.get("level_specialized_equiv") and has_evidence(
        r, "level_specialized_equiv_cert", "has_level_specialized_equiv_cert")
    if verified(l.get("equiv_cert")):
        b.fact("A ↔ B proved directly")
    elif restricted:
        b.note("No direct proof of A ↔ B at general universes found within budget.")
    else:
        b.note("No direct proof of A ↔ B found within budget.")
    if l.get("status") == "INEQUIVALENT" and verified(l.get("certificate")):
        b.fact("A and B are inequivalent" + specialization(r), "from checked truth values" if
               "REFUTED_FALSE" in states and any(x in true for x in states) else "from the checked residual")
    if restricted:
        b.fact("A ↔ B proved at a universe specialization")
        b.details["level_specialized_equiv_cert"] = r.get("level_specialized_equiv_cert") or True
    if l.get("advisory_warning"):
        b.note("Caution: " + (prose(l["advisory_warning"]) or "see the recorded advisory in verbose output."))
    return b


def completeness(s):
    obs = s.get("observation") or {}
    if obs.get("reason") == "alignment_not_attempted":
        return "matching was not attempted"
    complete = obs.get("enumeration_exhausted") if obs else s.get("all_alignments_complete")
    if complete is True:
        if obs or s.get("alignments_checked", 0) > 0:
            return "all matchings checked"
        return "no enumerated matching recorded"
    if complete is False:
        return "matching search truncated at its budget"
    return "matching completeness unreported"


def decomposition(b, s):
    for key, name in SIDES:
        if s.get(key + "_decomposition_kernel_checked") is False:
            b.note(f"{name}: decomposition did not pass kernel checking.")


def unavailable(s):
    if not s:
        return "Not checked: no structural analysis recorded."
    obs = s.get("observation") or {}
    if obs.get("reason") == "alignment_not_attempted":
        return "Not checked: matching was not attempted."
    if s.get("aligned") is False:
        if not obs:
            return "No alignment recorded (search completeness unreported)."
        return "Not applicable: the statements could not be aligned (" + completeness(s) + ")."
    return "Undecided: no result recorded."


RELATIONS = {
    "ALIGNED_EQUIVALENT": "the aligned premises and conclusions are equivalent",
    "LEFT_BROADER_DOMAIN": "A has a broader premise domain",
    "RIGHT_BROADER_DOMAIN": "B has a broader premise domain",
    "LEFT_SHARPER_CONCLUSION": "A has a stronger conclusion on shared premises",
    "RIGHT_SHARPER_CONCLUSION": "B has a stronger conclusion on shared premises",
    "LEFT_TIGHTER_SUBJECT_BOUND": "A has a tighter bound on the abstracted term",
    "RIGHT_TIGHTER_SUBJECT_BOUND": "B has a tighter bound on the abstracted term",
    "DISJOINT_CONCLUSIONS": "the conclusions are disjoint on shared premises",
    "SEPARATED_COMPONENTS": "the aligned components are separated",
}
TARGETS = {
    "ASSUMPTIONS": "premises", "CONCLUSIONS_ON_SHARED": "conclusion on shared premises",
    "CONCLUSIONS_UNCONDITIONAL": "unconditional conclusion", "ABSTRACT_SUBJECT_BOUND": "abstracted bound",
}


def components(b, match, index):
    c = match.get("components") or {}
    prefix = f"Matching {index}" if index is not None else "Aligned component summary"
    pairs = [f"A {code(p['var_a'])} ↔ B {code(p['var_b'])}" for p in c.get("variable_map", [])
             if "var_a" in p and "var_b" in p]
    if pairs:
        b.note(prefix + ": " + ", ".join(pairs))
    elif index is not None:
        b.note(prefix + ": no variable names recorded")
    summary = RELATIONS.get(match.get("relation"))
    if summary:
        text = f"{prefix}: {summary}"
        if has_evidence(match, "relation_cert", "has_contract_cert"):
            b.fact(text)
        else:
            b.note(text + " (component summary)")
    for subject, forward, backward in (
        ("Premises", "a_assumptions_imply_b", "b_assumptions_imply_a"),
        ("Conclusions on shared premises", "a_conclusion_implies_b_on_shared", "b_conclusion_implies_a_on_shared"),
        ("Unconditional conclusions", "a_conclusion_implies_b_unconditional", "b_conclusion_implies_a_unconditional"),
    ):
        labels = {"PROVED": "proved", "DISPROVED": "disproved", "UNPROVED": "undecided"}
        pair = [labels.get(c.get(k), "undecided") for k in (forward, backward)]
        if pair != ["undecided", "undecided"]:
            # A summary direction need not have its own serialized certificate.
            b.note(f"{subject}: A → B {pair[0]}, B → A {pair[1]} (component search)")
    wits = list(c.get("separation_witnesses") or [])
    abstract = c.get("abstract_subject_witness")
    if abstract and abstract not in wits:
        wits.append(abstract)
    certified_witness = False
    for witness in wits:
        if not verified(witness.get("certificate")):
            continue
        where = TARGETS.get(witness.get("target"), "component")
        yes, no = witness.get("holds_in"), witness.get("fails_in")
        if {yes, no} != {"A", "B"}:
            continue
        values = assignment(witness.get("assignment"), witness.get("label"))
        text = f"Separation witness ({where}): holds in {yes}, fails in {no}"
        if witness.get("abstracted_term"):
            text += " for the abstracted term " + code(witness["abstracted_term"])
        b.fact(text + (" at " + values if values else ""))
        certified_witness = True
    if verified(match.get("refutation_cert")):
        b.fact(f"{prefix} is refuted")
    elif not summary and not certified_witness:
        b.note(f"{prefix}: component separation undecided (no proof found within budget)")


def difference(r):
    s = r.get("structural_diff") or {}
    b = Block("Difference")
    matches = s.get("correspondences") or []
    b.details = {"correspondences": matches, "contract_rel": s.get("contract_rel")}
    if not s.get("aligned"):
        b.note(unavailable(s))
    else:
        b.search_scope = completeness(s)
        b.note("Matching search: " + b.search_scope + ".")
        summary = s.get("component_diff") or s.get("contract_rel") in RELATIONS
        if not matches and summary:
            components(b, {"components": s.get("component_diff"), "relation": s.get("contract_rel"),
                           "has_contract_cert": s.get("has_contract_cert")}, None)
            b.details["component_diff"] = s.get("component_diff")
        for index, match in enumerate(matches, 1):
            components(b, match, index)
        if (s.get("all_alignments_refuted") and s.get("all_alignments_complete")
                and s.get("alignments_checked") == len(matches) and matches
                and all(verified(m.get("refutation_cert")) for m in matches)):
            b.fact("Every admissible matching is refuted", "from the checked witnesses for all matchings")
        if not matches and not summary:
            b.note("Component difference undecided (no matching evidence recorded).")
    decomposition(b, s)
    return b


def residual(r):
    s = r.get("structural_diff") or {}
    rr = s.get("residual") or r.get("residual") or {}
    b = Block("Residual", details=rr)
    status = rr.get("status")
    if status == "TRIVIAL_TRUE":
        b.note("The remaining proposition is " + code("True") + ".")
        return b
    if status != "REDUCED" or not rr.get("residual_stmt"):
        if not s.get("aligned"):
            b.note(unavailable(s))
        elif status == "NOT_APPLICABLE":
            b.note("Not applicable: the comparison did not require residual reduction.")
        elif status == "UNREDUCED":
            b.note("Undecided: reduction produced no smaller certified proposition.")
        else:
            b.note("Not checked: no residual recorded.")
        return b
    b.note("Remaining proposition R: " + code(rr["residual_stmt"]))
    target = {"CLOSED_IFF": "A ↔ B", "LOGICAL": "pointwise logical equivalence under the matchings",
              "CONTRACT": "equivalence of the aligned premises and conclusions"}.get(rr.get("target_kind"))
    if target and verified(rr.get("exact_target_cert")):
        b.fact("R is exact for " + target)
    if verified(rr.get("sufficiency_cert")):
        b.fact("R is sufficient for A ↔ B")
    elif not verified(rr.get("exact_target_cert")):
        b.note("The relation of R to A ↔ B is undecided (no bridge certificate recorded).")
    status = rr.get("refute_status")
    if verified(rr.get("exact_refute_cert")) and status in ("REFUTED_IN_DOMAIN", "REFUTED_OFF_DOMAIN"):
        value = assignment(rr.get("refute_assignments"), rr.get("refute_witness"))
        text = "R is false" + (" at " + value if value else "")
        if status == "REFUTED_OFF_DOMAIN":
            text += " (off-domain, not counted as a refutation)"
        else:
            text += " (in-domain)"
        b.fact(text)
    else:
        b.note("Refutation undecided (no proof found within budget).")
    return b


def structure(r):
    s = r.get("structural_diff") or {}
    obs = s.get("observation") or {}
    # The whole block describes the elaborated inputs and search, including formulas.
    b = Block("Structure  " + DESCRIPTION, details=obs)
    if not obs:
        b.lines.append("Not applicable: the statements were aligned." if s.get("aligned") else unavailable(s))
    else:
        a, other = (obs.get(k) or {} for k, _ in SIDES)
        reasons = {
            "object_variable_count_mismatch": f"different numbers of variables (A: {len(a.get('variables', []))}, B: {len(other.get('variables', []))})",
            "premise_proof_dependency": "a variable type or conclusion depends on a premise proof",
            "no_type_compatible_mapping": "no type-compatible matching",
            "search_budget_exhausted": "no matching found within budget",
            "alignment_not_attempted": "whole-statement analysis returned before matching",
        }
        b.lines.append("Not aligned: " + reasons.get(obs.get("reason"), "reason unreported") + ". " +
                       completeness(s).capitalize() + ".")
        for key, name in SIDES:
            side = obs.get(key) or {}
            for field_name in ("variables", "instances", "premises"):
                values = []
                for binder in side.get(field_name, []):
                    value = code(binder["name"] + " : " + binder["type"])
                    deps = binder.get("depends_on_premise_proofs") or []
                    if deps:
                        value += " (depends on " + ", ".join(map(code, deps)) + ")"
                    values.append(value)
                b.lines.append(f"{name} {field_name}: " + (", ".join(values) or "none"))
            value = code(side["conclusion"]) if side.get("conclusion") else "unreported"
            deps = side.get("conclusion_depends_on_premise_proofs") or []
            if deps:
                value += " (depends on " + ", ".join(map(code, deps)) + ")"
            b.lines.append(f"{name} conclusion: " + value)
    decomposition(b, s)
    return b


MODULES = dict(zip(SECTIONS, (verdict, truth, relation, difference, residual, structure)))


def input_status(status):
    if "TIMEOUT" in status:
        return "comparison timed out"
    if "CRASH" in status:
        return "comparison process exited unexpectedly"
    return {"PRED_COMPILE_ERROR": "B failed to compile", "REF_COMPILE_ERROR": "A failed to compile",
            "REF_ENV_SKIPPED": "the environment for A could not be prepared",
            "ENV_SKIPPED": "the environment could not be prepared"}.get(status, "comparison did not complete")


def render(record, sections=SECTIONS, omit_empty=False, verbose=False):
    """Report requested sections in canonical order. Never infer a dataset role."""
    if not isinstance(record, dict):
        raise ValueError("expected one JSON object")
    selected = set(sections)
    unknown = selected.difference(SECTIONS)
    if unknown:
        raise ValueError("unknown sections: " + ", ".join(sorted(unknown)))
    status = record.get("status", "OK")
    if status != "OK":
        return f"Input: {input_status(str(status))}; no result available.  {DESCRIPTION}"
    # Batch diagnostics can contain thousands of unrelated search nodes.
    # Normalize just the report inputs; preserve code and math as opaque strings.
    keys = {"verdict", "method", "has_cert", "cert_kind", "kernel_cert", "statement_truth",
            "logical_relation", "structural_diff", "residual", "s1_refute_witness", "s2_refute_witness",
            "level_specialized_equiv", "level_specialized_equiv_cert", "has_level_specialized_equiv_cert"}
    r = {}
    for raw_key, value in record.items():
        key = snake_key(raw_key)
        if key in keys:
            r[key] = normalize(value)
    blocks = [MODULES[key](r) for key in SECTIONS if key in selected]
    return "\n\n".join(b.format(verbose) for b in blocks if not omit_empty or b.evidence)


def read_records(stream):
    """Stream JSONL one row at a time; also accept pretty-printed compare JSON."""
    for line in stream:
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            obj = json.loads(line + stream.read())
        yield obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sections", default=",".join(SECTIONS), help="comma-separated module names")
    parser.add_argument("--omit-empty", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    sub = parser.add_subparsers(dest="command", required=True)
    read = sub.add_parser("render", help="render a JSON object or JSONL (stdin by default)")
    read.add_argument("path", nargs="?", type=Path)
    compare = sub.add_parser("compare", help="run stat-diff compare --json and render its result")
    compare.add_argument("--bin", help="use this executable with the current Lean environment")
    compare.add_argument("--full-mathlib", action="store_true")
    compare.add_argument("a")
    compare.add_argument("b")
    args = parser.parse_args()
    try:
        if args.command == "compare":
            repo = Path(__file__).resolve().parents[1]
            program = [args.bin] if args.bin else ["lake", "env", ".lake/build/bin/stat-diff"]
            cmd = program + ["compare", "--json", args.a, args.b]
            if args.full_mathlib:
                cmd.append("--full-mathlib")
            proc = subprocess.run(cmd, cwd=None if args.bin else repo, stdout=subprocess.PIPE, text=True)
            if proc.returncode:
                return proc.returncode
            records = [json.loads(proc.stdout)]
        else:
            stream = args.path.open(encoding="utf-8") if args.path else sys.stdin
            records = read_records(stream)
        try:
            for i, record in enumerate(records):
                if i:
                    print()
                print(render(record, args.sections.split(","), args.omit_empty, args.verbose))
        finally:
            if args.command == "render" and args.path:
                stream.close()
    except (OSError, ValueError) as err:
        parser.exit(1, str(err) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
