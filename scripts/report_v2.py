"""English presentation of v2 and guarded v3 evidence. The input record is read-only."""
import argparse
import json
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

SECTIONS = ("verdict", "truth", "relation", "difference", "residual", "structure")
FOOTER = "Every result stated above as proved, true, false, or differing is checked by the Lean kernel."
SIDES = (("left", "A"), ("right", "B"))
OPEN = "undecided (none found within budget)"


def snake_key(key):
    chars = []
    for i, ch in enumerate(key):
        if i and ch.isupper() and key[i-1] != "_" and (
            not key[i-1].isupper() or (i+1 < len(key) and key[i+1].islower())
        ):
            chars.append("_")
        chars.append(ch.lower())
    return "".join(chars)


def normalize(value):
    if isinstance(value, list):
        return [normalize(item) for item in value]
    if isinstance(value, dict):
        return {snake_key(key): normalize(item) for key, item in value.items()}
    return value


def verified(cert):
    return (isinstance(cert, dict) and cert.get("kernel_verified") is True
            and bool(cert.get("cert_kind")) and bool(cert.get("theorem_type")))


def certificates(value):
    if isinstance(value, dict):
        if verified(value):
            yield value
        else:
            for item in value.values():
                yield from certificates(item)
    elif isinstance(value, list):
        for item in value:
            yield from certificates(item)


def code(value):
    text = str(value)
    fence = chr(96)
    while fence in text:
        fence += chr(96)
    pad = " " if text.startswith(chr(96)) or text.endswith(chr(96)) else ""
    return fence + pad + text + pad + fence


def assignment(items, label=None):
    pairs = [code(f"{x['var']} := {x['value']}") for x in items or []
             if x.get("var") and x.get("value") is not None]
    if pairs:
        return ", ".join(pairs)
    # Some old records contain just a single assignment label.
    label = (label or "").removeprefix("[pass2]").strip()
    name, sep, value = label.partition(":=")
    if sep and name.strip().replace("'", "_").isidentifier() and value.strip():
        return code(label)
    return ""


def assignment_key(items):
    """Compare actual bound variables, types and values, independent of display order."""
    if not items or any(not x.get("var") or x.get("value") is None for x in items):
        return ()
    return tuple(sorted((x["var"], x.get("type") or "", x["value"]) for x in items))


@dataclass
class Fact:
    text: str
    proofs: tuple
    keys: tuple = ()       # Results also expressed by a more detailed section.
    human_only: bool = False
    witness: tuple = ()    # A concrete separation of premises or guarded conclusions.
    withheld: str = ""     # Same claim without its structural witness values.


@dataclass
class Note:
    text: str
    context: bool = False


@dataclass
class Block:
    title: str
    lines: list = field(default_factory=list)
    details: dict = field(default_factory=dict)
    formula: str = ""

    def claim(self, text, *proofs, keys=(), human_only=False, witness=(), withheld=""):
        if not proofs or not all(verified(p) for p in proofs):
            raise ValueError("a fact requires a verified certificate")
        self.lines.append(Fact(text, proofs, keys, human_only, witness, withheld))

    def note(self, text):
        self.lines.append(Note(text))


def first_cert(*items):
    return next((p for p in items if verified(p)), None)


def side_cert(side):
    if side.get("status") == "VACUOUS_TRUE":
        return first_cert(side.get("vacuity_certificate"))
    return first_cert(side.get("certificate"))


def sides(r):
    t = r.get("statement_truth") or {}
    return [t.get(k) or {} for k, _ in SIDES]


def scope_note(side):
    return " at the certified universe specialization" if side.get("universe_specialized") else ""


def source_note(side):
    return " (derived from an implication)" if side.get("source") == "derived_from_implication" else ""


def truth(r):
    block = Block("Each statement", details=r.get("statement_truth") or {})
    for i, ((_, name), side) in enumerate(zip(SIDES, sides(r)), 1):
        state = side.get("status")
        cert = side_cert(side)
        if not cert or state not in ("PROVED_TRUE", "REFUTED_FALSE", "VACUOUS_TRUE"):
            block.note(f"{name}  " + (OPEN if side else "undecided (truth search unreported)"))
            continue
        word = {"PROVED_TRUE": "true", "REFUTED_FALSE": "false",
                "VACUOUS_TRUE": "vacuously true (its premises cannot hold together)"}[state]
        witness = ""
        if state == "REFUTED_FALSE":
            witness = assignment(side.get("assignments"), side.get("witness") or r.get(f"s{i}_refute_witness"))
        text = f"{name}  {word}" + scope_note(side) + source_note(side)
        if witness:
            text += " — counterexample: " + witness
        state_key = {"PROVED_TRUE": "true", "REFUTED_FALSE": "false", "VACUOUS_TRUE": "vacuous"}[state]
        keys = (name + ":" + state_key,)
        if state == "VACUOUS_TRUE":
            keys += (name + ":true",)
        block.claim(text, cert, keys=keys)
    return block


def relation(r):
    l = r.get("logical_relation") or {}
    b = Block("Relation", details=dict(l))
    if not l:
        b.note("Undecided: no logical relation recorded.")
        return b
    pair = sides(r)
    certs = [side_cert(side) for side in pair]
    states = [side.get("status") if cert else None for side, cert in zip(pair, certs)]
    direct = first_cert(l.get("equiv_cert"))
    both_true = all(state in ("PROVED_TRUE", "VACUOUS_TRUE") for state in states)
    both_false = states == ["REFUTED_FALSE", "REFUTED_FALSE"]
    trivial = (both_true or both_false) and l.get("a_implies_b_by_truth") and l.get("b_implies_a_by_truth")
    if direct:
        b.claim("A ↔ B has a direct proof.", direct, keys=("iff",))
    else:
        if trivial:
            reason = "true" if both_true else "false"
            scope = " at the recorded universe scope" if any(s.get("universe_specialized") for s in pair) else ""
            b.claim(f"No direct proof of A ↔ B was found (holds only trivially because both are {reason}{scope}).",
                    *certs, human_only=True)
        for key, arrow, src, dst in (("a_implies_b", "A → B", 0, 1), ("b_implies_a", "B → A", 1, 0)):
            cert = first_cert(l.get(key + "_cert"))
            if cert:
                scope = " with a universe-specialized premise" if cert.get("cert_kind") == "one_way_level_specialized_imp" else ""
                b.claim(arrow + " proved" + scope + ".", cert, keys=(key,))
            elif trivial:
                continue
            elif l.get(key + "_by_truth") and states[src] == "REFUTED_FALSE":
                b.claim(f"{arrow} holds trivially because {'AB'[src]} is false" + scope_note(pair[src]) + ".",
                        certs[src], human_only=True)
            elif l.get(key + "_by_truth") and states[dst] in ("PROVED_TRUE", "VACUOUS_TRUE"):
                b.claim(f"{arrow} holds trivially because {'AB'[dst]} is true.", certs[dst], human_only=True)
            elif l.get(key) == "DISPROVED" and l.get("status") == "INEQUIVALENT" and verified(l.get("certificate")):
                b.claim(arrow + " fails" + scope_note(pair[dst]) + ".", l["certificate"], human_only=True)
            else:
                b.note(arrow + " open.")
    if r.get("level_specialized_equiv") and not direct:
        scoped = first_cert(r.get("level_specialized_equiv_cert"))
        if scoped:
            b.claim("A ↔ B has a direct proof at a universe specialization.", scoped, keys=("specialized_iff",))
            b.details["level_specialized_equiv_cert"] = scoped
        elif r.get("has_level_specialized_equiv_cert"):
            b.note("Universe-specialized proof details unavailable.")
    warning = l.get("advisory_warning")
    if warning == "The equivalence certificate compares the closed propositions.":
        b.note("Caution: the comparison concerns A and B as whole statements.")
    elif warning == "Equivalence uses proofs of aligned components.":
        b.note("The comparison uses the matched premises and conclusions.")
    return b


@dataclass
class Finding:
    kind: str        # premise, conclusion, or contract
    description: str
    proof: dict
    index: int
    difference: bool = True
    witness: str = ""
    direction: str = ""
    localizes: bool = False
    assignment: tuple = ()
    withheld: str = ""


# Disjoint conclusions may both be false. Disjointness alone does not separate a matching.
RELATIONS = {
    "LEFT_BROADER_DOMAIN": ("premise", "Premises differ: A covers cases that B excludes", True),
    "RIGHT_BROADER_DOMAIN": ("premise", "Premises differ: B covers cases that A excludes", True),
    "LEFT_SHARPER_CONCLUSION": ("conclusion", "Conclusions differ on shared premises: A is stronger", True),
    "RIGHT_SHARPER_CONCLUSION": ("conclusion", "Conclusions differ on shared premises: B is stronger", True),
    "LEFT_TIGHTER_SUBJECT_BOUND": ("conclusion", "A has a tighter bound on the abstracted term", False),
    "RIGHT_TIGHTER_SUBJECT_BOUND": ("conclusion", "B has a tighter bound on the abstracted term", False),
    "DISJOINT_CONCLUSIONS": ("conclusion", "Conclusions are disjoint on shared premises", False),
    "SEPARATED_COMPONENTS": ("contract", "The aligned premises and conclusions differ", True),
}


def matching_findings(match, index):
    result = []
    rel = RELATIONS.get(match.get("relation"))
    cert = first_cert(match.get("relation_cert"))
    if cert and match.get("relation") == "ALIGNED_EQUIVALENT":
        # Several distinct theorem shapes share this tag in the frozen serializer.
        # Only contract_equiv contains both premise and conclusion directions.
        phrase = {
            "contract_equiv": "The aligned premises and conclusions are equivalent",
            "pointwise_equiv": "The matched statements are pointwise equivalent",
            "contrapositive_equiv": "The matched statements are contrapositives",
        }.get(cert["cert_kind"], "The matching yields a proof of A ↔ B")
        rel = ("contract", phrase, False)
    if rel and cert:
        kind, phrase, different = rel
        result.append(Finding(kind, phrase, cert, index, different,
                              localizes=different and kind in ("premise", "conclusion")))
    comp = match.get("components") or {}
    witnesses = list(comp.get("separation_witnesses") or [])
    abstract = comp.get("abstract_subject_witness")
    if abstract and abstract not in witnesses:
        witnesses.append(abstract)
    for w in witnesses:
        cert = first_cert(w.get("certificate"))
        yes, no, target = w.get("holds_in"), w.get("fails_in"), w.get("target")
        if not cert or {yes, no} != {"A", "B"}:
            continue
        values = assignment(w.get("assignment"), w.get("label"))
        if target == "ASSUMPTIONS":
            kind, phrase = "premise", f"Premises differ: {yes} covers cases that {no} excludes"
            detail = f"satisfies {yes}'s premises but not {no}'s"
        elif target in ("CONCLUSIONS_ON_SHARED", "CONCLUSIONS_UNCONDITIONAL"):
            kind = "conclusion"
            area = "on shared premises" if target == "CONCLUSIONS_ON_SHARED" else "without assuming the premises"
            phrase = "Conclusions differ " + area
            detail = f"makes {yes}'s conclusion true and {no}'s false {area}"
        elif target == "ABSTRACT_SUBJECT_BOUND":
            kind, phrase = "conclusion", "The bounds differ in the abstracted problem"
            detail = f"satisfies the abstracted bound in {yes} but not in {no}"
        else:
            continue
        witness = "Witness: " + (values + " " + detail if values else detail.capitalize())
        withheld = "Witness: [values withheld] " + detail if values else ""
        if w.get("abstracted_term"):
            witness += " (abstracted term: " + code(w["abstracted_term"]) + ")"
            if withheld:
                withheld += " (abstracted term: " + code(w["abstracted_term"]) + ")"
        result.append(Finding(kind, phrase, cert, index, target != "ABSTRACT_SUBJECT_BOUND", witness, yes,
                              target in ("ASSUMPTIONS", "CONCLUSIONS_ON_SHARED"), assignment_key(w.get("assignment")), withheld))
    cert = first_cert(match.get("refutation_cert"))
    if cert and not any(f.difference and f.kind in ("contract", "premise") for f in result):
        result.append(Finding("contract", "The aligned premises and conclusions differ", cert, index))
    return result


@dataclass
class Alignment:
    findings: list
    count: int
    complete: object
    undecided: set

    def covers_all(self, findings):
        return self.complete is True and len({f.index for f in findings}) == self.count

    def describe(self, phrase, findings):
        supported = {f.index for f in findings}
        if self.covers_all(findings):
            if self.count == 1:
                return phrase
            return f"{phrase} (all {self.count} ways of matching the variables)"
        claim, _, detail = phrase.partition(": ")
        result = f"{claim} under {len(supported)} of {self.count} ways of matching the variables"
        if detail:
            result += f" ({detail})"
        # A conclusion witness outside the premises can occur even when the
        # comparison for that matching is still open. Count each matching once.
        pending = len(self.undecided - supported)
        if pending:
            result += f"; {pending} " + ("is" if pending == 1 else "are") + " undecided among the remaining matchings"
        if self.complete is False:
            result += "; enumeration was truncated"
        elif self.complete is None:
            result += "; enumeration completeness is unknown"
        return result


def analyze_alignment(r):
    s = r.get("structural_diff") or {}
    matches = s.get("correspondences") or []
    grouped = [matching_findings(m, i) for i, m in enumerate(matches)]
    if not grouped and s.get("aligned"):
        # A single CLI projection can include the global certificate as well. Use only
        # evidence available identically in both formats for ordinary report lines.
        grouped = [matching_findings({"components": s.get("component_diff")}, 0)]
    count = max(len(matches), s.get("alignments_checked") or 0, int(any(grouped)))
    # A local observation (for example, an unconditional difference between
    # conclusions) can coexist with an open matching of the guarded statements.
    settled = {i for i, m in enumerate(matches)
               if verified(m.get("refutation_cert")) or
               (m.get("relation") == "ALIGNED_EQUIVALENT" and verified(m.get("relation_cert"))
                and m["relation_cert"]["cert_kind"] == "contract_equiv")}
    return Alignment([f for items in grouped for f in items], count,
                     s.get("all_alignments_complete"), set(range(count)) - settled)


def split_limit(s):
    names = [name for key, name in SIDES if s.get(key + "_decomposition_kernel_checked") is False]
    return "Decomposition did not pass kernel checking for " + " and ".join(names) + "." if names else ""


def not_aligned(s):
    obs = s.get("observation") or {}
    if obs.get("reason") == "alignment_not_attempted":
        return "Not checked: matching was not attempted."
    if s.get("aligned") is False and obs:
        return "Not applicable: the statements could not be aligned."
    return "Not checked: no alignment result recorded."


def exact_difference_proofs(rr, target):
    if (rr.get("target_kind") == target and rr.get("exactness") == "EXACT"
            and rr.get("refute_status") == "REFUTED_IN_DOMAIN" and recorded_residual_refutation(rr)
            and verified(rr.get("exact_target_cert"))):
        return rr["exact_target_cert"], rr["exact_refute_cert"]
    return ()


def difference(r, align):
    s = r.get("structural_diff") or {}
    b = Block("Difference", details={k: s[k] for k in ("correspondences", "component_diff", "alignment_note",
              "alignments_checked", "all_alignments_complete", "all_alignments_refuted") if k in s})
    rr = s.get("residual") or r.get("residual") or {}
    residual_proofs = component_proofs(rr)
    if rr.get("target_kind") == "DOMAIN":
        if residual_proofs:
            b.claim(guarded_difference(rr) + ".", *residual_proofs, keys=("component_difference",))
            point = guarded_assignment(rr)
            if point and not any(f.localizes and f.assignment == assignment_key(point) for f in align.findings):
                b.claim("  Witness: " + assignment(point) + ".", *residual_proofs,
                        witness=assignment_key(point), withheld="  Witness: [values withheld].")
        elif (domain_outcome(rr) in ("OPEN", "PROVED") and rr["domain_report"].get("a") == "REFUTED"
              and (audit := layer_cert(rr, "refuted_A"))):
            b.claim("Unrestricted agreement of premises and conclusions fails. "
                    "This alone does not refute agreement on shared premises.", audit,
                    keys=("unrestricted_difference",))
    unlocalized = (residual_proofs and rr.get("target_kind") == "CONTRACT"
                   and not any(f.localizes for f in align.findings))
    if unlocalized:
        b.claim("A difference is certified (see Residual), not localized to premises or conclusions.", *residual_proofs, keys=("component_difference",))
    if not s.get("aligned") and not residual_proofs:
        b.note(not_aligned(s))
    elif not align.count and not align.findings:
        if not residual_proofs:
            b.note("No separate premise or conclusion comparison was recorded.")
        if align.complete is False:
            b.note("Variable matching stopped at the search budget.")
    else:
        phrases = {}
        for f in align.findings:
            phrases.setdefault((f.kind, f.description), []).append(f)
        contract_difference = any(f.difference and f.kind == "contract" for f in align.findings)
        for kind in ("premise", "conclusion", "contract"):
            statements = [(phrase, fs) for (k, phrase), fs in phrases.items() if k == kind]
            has_exact = any(f.description == "The aligned premises and conclusions are equivalent" for f in align.findings)
            if not statements and kind != "contract" and not (has_exact or residual_proofs or contract_difference):
                subject = "Premises" if kind == "premise" else "Conclusions"
                b.note(subject + ": no difference found.")
            for phrase, fs in statements:
                key = ("component" if kind == "contract" else kind) + "_difference" if fs[0].difference and align.covers_all(fs) else ""
                b.claim(align.describe(phrase, fs), *(f.proof for f in fs), keys=(key,) if key else ())
                # One concrete example per direction and scope; verbose retains every matching.
                seen = set()
                for f in fs:
                    if f.witness and f.direction not in seen:
                        b.claim("  " + f.witness + ".", f.proof, witness=f.assignment if f.localizes else (),
                                withheld="  " + f.withheld + "." if f.withheld else "")
                        seen.add(f.direction)
        if align.count > 1 and any(not align.covers_all(fs) for fs in phrases.values()):
            b.note("Counts are per finding. Each matching is counted once per line.")
        if align.count > 1 and align.undecided and not align.findings:
            b.note(f"{len(align.undecided)} of {align.count} examined variable matchings remain undecided.")
        if align.complete is False and not align.findings:
            b.note("Variable matching stopped at the search budget.")
    warning = split_limit(s)
    if warning:
        b.lines.append(Note(warning, context=True))
    return b


GUARDED_AGREEMENT = ("R holds exactly when some matching makes the premises equivalent everywhere "
                     "and the conclusions equivalent wherever both premises hold.")


SEPARATIONS = {
    "CERTIFIED_PREMISE_SEP": "The premises differ",
    "CERTIFIED_SHARED_CONC_SEP": "The conclusions differ on shared premises",
    "CERTIFIED_IN_DOMAIN_DISJUNCTIVE": "The premises differ or the conclusions differ on shared premises",
}


def guarded_cert(cert):
    """Require the axiom manifest supplied by the v3 kernel checker."""
    return (verified(cert) and isinstance(cert.get("axioms"), list)
            and all(a in ("propext", "Classical.choice", "Quot.sound") for a in cert["axioms"]))


def layer_cert(rr, kind):
    return next((c for c in rr.get("layer_certs") or () if guarded_cert(c) and c["cert_kind"] == kind), None)


def domain_bridge(rr):
    """Check the exported certificate roles and layout before presenting a guarded goal."""
    d = rr.get("domain_report") or {}
    mode = {"REDUCED": "compressed", "SPLIT_ONLY": "split_only", "UNREDUCED": "unreduced"}.get(rr.get("status"))
    n, cap = d.get("residual_nodes"), d.get("one_guard_nodes")
    if not (rr.get("target_kind") == "DOMAIN" and rr.get("exactness") == "EXACT"
            and rr.get("alignment_complete") is True and rr.get("residual_stmt")
            and mode and d.get("layout") == mode and d.get("guards")
            and isinstance(n, int) and isinstance(cap, int) and 0 < n == rr.get("residual_ast_nodes")
            and cap > 0 and (n < cap) == (mode == "compressed")
            and (mode != "split_only" or (d.get("profile") != "T_B"
                and any(len(pair) == 2 for pair in d.get("components") or ())))
            and all(layer_cert(rr, name) for name in ("A_to_B", "B_iff_one_guard", "B_to_L", "L_to_E"))
            and guarded_cert(rr.get("exact_target_cert")) and guarded_cert(rr.get("sufficiency_cert"))
            and rr["exact_target_cert"]["cert_kind"] == "residual_exact_domain"
            and rr["sufficiency_cert"]["cert_kind"] == "residual_suff_exact_domain"):
        return ()
    return rr["exact_target_cert"], rr["sufficiency_cert"]


def domain_outcome(rr):
    """An auxiliary negative unrestricted comparison is never a negative guarded comparison."""
    if not domain_bridge(rr):
        return None
    state = rr["domain_report"].get("b")
    neg, pos = rr.get("exact_refute_cert"), rr.get("exact_prove_cert")
    if state == "REFUTED":
        cert = layer_cert(rr, "refuted_B")
        if (cert and guarded_cert(neg) and cert["theorem_type"] == neg["theorem_type"] and not pos
                and rr.get("refuted_target") is True and rr.get("in_domain_sep_status") in SEPARATIONS
                and rr.get("refute_status") == "REFUTED_IN_DOMAIN" and rr.get("refuted") is True
                and not layer_cert(rr, "proved_B")):
            return state
    elif (not neg and not rr.get("refuted_target") and not rr.get("refuted") and not rr.get("refute_status")
          and not rr.get("in_domain_sep_status") and not layer_cert(rr, "refuted_B")):
        positive = layer_cert(rr, "proved_B")
        if (state == "PROVED" and guarded_cert(pos) and positive and pos["theorem_type"] == positive["theorem_type"]
                and layer_cert(rr, "proved_L") and layer_cert(rr, "proved_E")):
            return state
        if state == "OPEN" and not pos and not positive:
            return state
    return None


def guarded_difference(rr):
    text = SEPARATIONS[rr["in_domain_sep_status"]]
    if len(rr["domain_report"]["guards"]) > 1:
        text += " across all variable matchings"
    if rr.get("universe_specialized"):
        text += " at universe level zero"
    return text


def component_proofs(rr):
    return exact_difference_proofs(rr, "CONTRACT") or exact_difference_proofs(rr, "DOMAIN")


def guarded_assignment(rr):
    # A flattened array of assignments for multiple matchings is not a single point.
    if len(rr["domain_report"]["guards"]) == 1:
        return rr.get("concrete_witness")


def guarded_residual(rr, b, also_difference):
    state = domain_outcome(rr)
    if not state:
        b.note("Incomplete guarded comparison record.")
        return b
    exact, suff = domain_bridge(rr)
    b.formula = rr["residual_stmt"]
    intro = GUARDED_AGREEMENT
    if rr["status"] == "SPLIT_ONLY":
        intro += " The comparison was split into components without reducing its total size."
    elif rr["status"] == "UNREDUCED":
        intro += " No compression is claimed."
    b.claim(intro, exact)
    if state == "REFUTED":
        scope = " at universe level zero" if rr.get("universe_specialized") else ""
        text = "R is false" + scope + ". This alone does not refute A ↔ B."
        point = guarded_assignment(rr)
        if not also_difference:
            text += " " + guarded_difference(rr) + "."
            if point:
                text += " A certified assignment is " + assignment(point) + "."
        b.claim(text, exact, rr["exact_refute_cert"], layer_cert(rr, "refuted_B"),
                keys=("component_difference",), witness=assignment_key(point))
    elif state == "PROVED":
        b.claim("The guarded comparison holds and A ↔ B is proved.", exact, rr["exact_prove_cert"],
                layer_cert(rr, "proved_B"), layer_cert(rr, "proved_E"), keys=("iff",))
    else:
        b.claim("Proving R suffices for A ↔ B. Refuting R alone would not refute A ↔ B.", suff)
        b.note("R is open.")
    return b


def recorded_residual_refutation(rr):
    """Require the reported domain outcome and a proof of the corresponding negation."""
    if rr.get("target_kind") == "DOMAIN":
        return domain_outcome(rr) == "REFUTED"
    status = rr.get("refute_status")
    if status != "REFUTED_OFF_DOMAIN" and not (status == "REFUTED_IN_DOMAIN" and rr.get("refuted") is True):
        return False
    neg = first_cert(rr.get("exact_refute_cert"))
    stmt = rr.get("residual_stmt")
    if not (neg and stmt and rr.get("status") == "REDUCED"):
        return False
    if rr.get("exactness") == "EXACT" and verified(rr.get("exact_target_cert")):
        return True
    # Frozen v2 exports a negated target. Without an exact bridge, accept only
    # an independent negation of the literal R, never a negation of another target.
    return neg["theorem_type"] in ("¬" + stmt, "¬ " + stmt, "¬(" + stmt + ")", "¬ (" + stmt + ")")


def residual(r, also_difference=False):
    s = r.get("structural_diff") or {}
    rr = s.get("residual") or r.get("residual") or {}
    b = Block("Residual", details=rr)
    if rr.get("target_kind") == "DOMAIN":
        return guarded_residual(rr, b, also_difference)
    if rr.get("status") == "TRIVIAL_TRUE":
        b.note("Not applicable: no residual was required.")
        return b
    if rr.get("status") != "REDUCED" or not rr.get("residual_stmt"):
        if not s.get("aligned"):
            b.note(not_aligned(s))
        elif rr.get("status") == "UNREDUCED":
            b.note("No smaller certified residual was found.")
        elif rr.get("status") == "NOT_APPLICABLE":
            b.note("Not applicable: no residual was required.")
        else:
            b.note("Not checked: no residual recorded.")
        return b
    stmt = rr["residual_stmt"]
    exact = first_cert(rr.get("exact_target_cert")) if rr.get("exactness") == "EXACT" else None
    suff = first_cert(rr.get("sufficiency_cert"))
    neg = first_cert(rr.get("exact_refute_cert"))
    kind, status = rr.get("target_kind"), rr.get("refute_status")
    terms = {"CONTRACT": "the aligned premises and conclusions are equivalent",
             "LOGICAL": "the matched statements are pointwise equivalent",
             "CLOSED_IFF": "A and B are equivalent"}
    b.formula = stmt
    if exact and kind in terms:
        b.claim(terms[kind][0].upper() + terms[kind][1:] + " exactly when R holds", exact)
    refuted = recorded_residual_refutation(rr)
    if suff and not refuted and not (exact and kind == "CLOSED_IFF"):
        b.claim("R is sufficient for A ↔ B" if exact else "R is only sufficient for A ↔ B", suff)
    if not refuted:
        b.note("R is open.")
        return b
    value = assignment(rr.get("refute_assignments"), rr.get("refute_witness"))
    text = "R is false" + (" at " + value if value else "")
    proofs = (neg, exact) if exact else (neg,)
    if status == "REFUTED_OFF_DOMAIN":
        text += " (off-domain, not counted as a refutation)"
    elif exact and kind == "CLOSED_IFF":
        text += ", so A and B are not equivalent"
    elif exact and kind == "CONTRACT":
        text += ", so the aligned premises and conclusions differ"
    elif exact and kind == "LOGICAL":
        text += ", so the matched statements are not pointwise equivalent"
    elif suff:
        text += "; R is only sufficient, so this does not settle A ↔ B"
        proofs += (suff,)
    key = {"CONTRACT": "component_difference", "CLOSED_IFF": "not_iff"}.get(kind)
    b.claim(text, *proofs, keys=(key,) if key and exact and status == "REFUTED_IN_DOMAIN" else ())
    return b


def structure(r):
    s = r.get("structural_diff") or {}
    obs = s.get("observation") or {}
    b = Block("Structure (description, not a proof)", details=obs)
    if not obs:
        b.note("Not applicable: the statements were aligned." if s.get("aligned") else not_aligned(s))
    else:
        a, other = (obs.get(k) or {} for k, _ in SIDES)
        complete = obs.get("enumeration_exhausted")
        reasons = {
            "object_variable_count_mismatch": f"different numbers of variables (A: {len(a.get('variables', []))}, B: {len(other.get('variables', []))})",
            "premise_proof_dependency": "a variable type or conclusion depends on a premise proof",
            "no_type_compatible_mapping": "no compatible matching exists" if complete is True else "none found within budget",
            "search_budget_exhausted": "none found within budget",
            "alignment_not_attempted": "whole-statement analysis returned before matching was attempted",
        }
        reason = reasons.get(obs.get("reason"), "reason unreported")
        b.note("Not aligned: " + reason + "." + (" All matchings were checked." if complete is True else ""))
        for field_name in ("variables", "instances", "premises", "conclusion"):
            b.note(field_name.capitalize())
            for side_key, name in SIDES:
                side = obs.get(side_key) or {}
                if field_name == "conclusion":
                    text = code(side["conclusion"]) if side.get("conclusion") else "unreported"
                    deps = side.get("conclusion_depends_on_premise_proofs") or []
                    if deps:
                        text += " (depends on " + ", ".join(map(code, deps)) + ")"
                else:
                    vals = []
                    for item in side.get(field_name, []):
                        text = code(item["name"] + " : " + item["type"])
                        deps = item.get("depends_on_premise_proofs") or []
                        if deps:
                            text += " (depends on " + ", ".join(map(code, deps)) + ")"
                        vals.append(text)
                    text = ", ".join(vals) or "none"
                b.note(f"  {name}: {text}")
    if split_limit(s):
        b.note(split_limit(s))
    return b


VERDICTS = {
    "EQUIVALENT": ("A ↔ B proved", ("iff",)),
    "BOTH_TRUE": ("A and B are both true", ("A:true", "B:true")),
    "BOTH_FALSIFIED": ("A and B are both false", ("A:false", "B:false")),
    "LEFT_FALSIFIED": ("A is false", ("A:false",)),
    "RIGHT_FALSIFIED": ("B is false", ("B:false",)),
    "LEFT_TRUE_RIGHT_FALSE": ("A is true and B is false", ("A:true", "B:false")),
    "RIGHT_TRUE_LEFT_FALSE": ("A is false and B is true", ("A:false", "B:true")),
    "VACUOUS_LEFT": ("A is vacuously true", ("A:vacuous",)),
    "VACUOUS_RIGHT": ("B is vacuously true", ("B:vacuous",)),
    "VACUOUS_BOTH": ("A and B are both vacuously true", ("A:vacuous", "B:vacuous")),
    "BOTH_DIRECTIONS_PROVED": ("Both directions hold within their respective universe scopes", ("a_implies_b", "b_implies_a")),
    "IMPLIES_LEFT_ONLY": ("A → B proved", ("a_implies_b",)),
    "IMPLIES_RIGHT_ONLY": ("B → A proved", ("b_implies_a",)),
}


def verdict(r, align):
    tag = r.get("verdict")
    logical = r.get("logical_relation") or {}
    a, other = sides(r)
    label, keys = VERDICTS.get(tag, ("", ()))
    top = first_cert(r.get("kernel_cert"))
    proofs = []
    if keys and r.get("has_cert") is not False:
        if top:
            proofs = [top]  # The CLI serializes the verdict's own certificate.
        else:
            # The batch format keeps those certificates in the individual layers.
            for key in keys:
                if key == "iff":
                    cert = first_cert(logical.get("equiv_cert"))
                elif key in ("a_implies_b", "b_implies_a"):
                    cert = first_cert(logical.get(key + "_cert"))
                else:
                    name, state = key.split(":")
                    side = a if name == "A" else other
                    allowed = {"true": ("PROVED_TRUE", "VACUOUS_TRUE"), "false": ("REFUTED_FALSE",),
                               "vacuous": ("VACUOUS_TRUE",)}
                    cert = side_cert(side) if side.get("status") in allowed[state] else None
                if not cert:
                    proofs = []
                    break
                proofs.append(cert)
    b = Block("Verdict", details={"verdict": tag, "method": r.get("method"),
              "certificate": logical.get("certificate") or top})
    if proofs:
        text = label
        if tag in ("IMPLIES_LEFT_ONLY", "IMPLIES_RIGHT_ONLY"):
            if proofs[0].get("cert_kind") == "one_way_level_specialized_imp":
                text += " with a universe-specialized premise"
        elif "FALS" in tag or tag.endswith("TRUE_LEFT_FALSE"):
            scoped = [name for (_,name),side in zip(SIDES,(a,other)) if side.get("universe_specialized")]
            if scoped:
                text += " (universe specialization for " + " and ".join(scoped) + ")"
        if tag in ("LEFT_FALSIFIED", "RIGHT_FALSIFIED"):
            text += source_note(a if tag == "LEFT_FALSIFIED" else other)
        b.claim(text, *proofs, keys=keys)
        if tag.startswith("IMPLIES_"):
            b.note("B → A open." if tag == "IMPLIES_LEFT_ONLY" else "A → B open.")
    else:
        b.note("Undecided as whole statements.")
    s = r.get("structural_diff") or {}
    rr = s.get("residual") or r.get("residual") or {}
    whole = exact_difference_proofs(rr, "CLOSED_IFF")
    components = component_proofs(rr)
    if components and rr.get("target_kind") == "DOMAIN":
        b.claim(guarded_difference(rr), *components, keys=("component_difference",))
    elif whole:
        if not proofs:
            b.lines.clear()
        b.claim("A and B are not equivalent", *whole, keys=("not_iff",))
    else:
        # A local observation belongs in Difference until it covers every matching.
        for kind, phrase in (("premise", "Their premises differ"), ("contract", "The aligned premises and conclusions differ"),
                             ("conclusion", None)):
            fs = [f for f in align.findings if f.kind == kind and f.difference]
            if kind == "conclusion":
                if components:
                    fs = [f for f in fs if f.localizes]
                # Preserve the domain of each claim; do not combine unlike evidence.
                phrases = dict.fromkeys(f.description for f in fs)
                phrase = next((p for p in phrases if align.covers_all([f for f in fs if f.description == p])), None)
                fs = [f for f in fs if f.description == phrase]
            if fs and align.covers_all(fs):
                key = ("component" if kind == "contract" else kind) + "_difference" if fs[0].difference and align.covers_all(fs) else ""
                b.claim(align.describe(phrase, fs), *(f.proof for f in fs), keys=(key,) if key else ())
                break
        else:
            if components:
                b.claim("The aligned premises and conclusions differ", *components, keys=("component_difference",))
    if len(b.lines) > 1 and isinstance(b.lines[-1], Fact) and split_limit(s):
        b.lines[-1].text += " (" + split_limit(s).rstrip(".") + ")"
    return b


def input_status(status):
    if "TIMEOUT" in status:
        return "comparison timed out"
    if "CRASH" in status:
        return "comparison process exited unexpectedly"
    return {"PRED_COMPILE_ERROR": "B failed to compile", "REF_COMPILE_ERROR": "A failed to compile",
            "REF_ENV_SKIPPED": "the environment for A could not be prepared",
            "ENV_SKIPPED": "the environment could not be prepared"}.get(status, "comparison did not complete")


KEYS = {"verdict", "method", "has_cert", "kernel_cert", "statement_truth", "logical_relation",
        "structural_diff", "residual", "s1_refute_witness", "s2_refute_witness",
        "level_specialized_equiv", "level_specialized_equiv_cert", "has_level_specialized_equiv_cert",
        "level_specialized_equiv_cert_kind"}


def report_blocks(record, sections=None, *, compact=False, omit_empty=False):
    default = sections is None
    selected = set(SECTIONS if default else [sections] if isinstance(sections, str) else sections)
    if selected - set(SECTIONS):
        raise ValueError("unknown sections: " + ", ".join(sorted(selected - set(SECTIONS))))
    r = {snake_key(k): normalize(v) for k, v in record.items() if snake_key(k) in KEYS}
    s = r.get("structural_diff") or {}
    if default and s.get("aligned") and not s.get("observation"):
        selected.discard("structure")
    align = analyze_alignment(r) if selected.intersection(("verdict", "difference")) else None
    builders = {"verdict": lambda: verdict(r, align), "truth": lambda: truth(r),
                "relation": lambda: relation(r), "difference": lambda: difference(r, align),
                "residual": lambda: residual(r, "difference" in selected), "structure": lambda: structure(r)}
    blocks = {key: builders[key]() for key in SECTIONS if key in selected}

    # Every fact must point to an actual certificate in this normalized input.
    source = {id(cert) for cert in certificates(r)}
    for block in blocks.values():
        for line in block.lines:
            if isinstance(line, Fact) and (not line.proofs or any(id(c) not in source for c in line.proofs)):
                raise ValueError("a fact cites a certificate absent from this record")

    if compact:
        for block in blocks.values():
            limits = [line.text for line in block.lines if isinstance(line, Note) and line.context]
            block.lines = [line for line in block.lines if isinstance(line, Fact) and not line.human_only]
            if limits:
                for fact in block.lines:
                    caveat = " (" + " ".join(limits) + ")"
                    fact.text += caveat
                    if fact.withheld:
                        fact.withheld += caveat
        if default and "difference" in blocks and "residual" in blocks:
            rr = s.get("residual") or r.get("residual") or {}
            key = assignment_key(rr.get("refute_assignments"))
            if key and align.count == 1 and exact_difference_proofs(rr, "CONTRACT") and any(
                line.witness == key for line in blocks["difference"].lines
            ):
                del blocks["residual"]
        if "verdict" in blocks:
            detailed = {key for name, block in blocks.items() if name != "verdict" for line in block.lines for key in line.keys}
            summary = blocks["verdict"]
            summary.lines = [line for line in summary.lines if not line.keys or not detailed.issuperset(line.keys)]
    return [b for b in blocks.values() if not (compact or omit_empty) or any(isinstance(x, Fact) for x in b.lines)]


def format_block(block, verbose):
    lines = [line.text for line in block.lines]
    if block.formula:
        lines.insert(0, "R: " + code(block.formula))
    if block.title == "Verdict":
        body = "Verdict: " + " ".join(line.rstrip(".") + "." for line in lines)
    else:
        body = block.title + "\n" + "\n".join("  " + line for line in lines)
    if verbose and block.details:
        raw = json.dumps(block.details, ensure_ascii=False, sort_keys=True, indent=2)
        body += "\nRecorded details:\n" + chr(96)*3 + "json\n" + raw + "\n" + chr(96)*3
    return body


def render(record, sections=None, compact=False, verbose=False, omit_empty=False):
    if not isinstance(record, dict):
        raise ValueError("expected one JSON object")
    if record.get("status", "OK") != "OK":
        return "Input: " + input_status(str(record.get("status"))) + "; no result available."
    blocks = report_blocks(record, sections, compact=compact, omit_empty=omit_empty)
    if not blocks:
        return ""
    return "\n\n".join([format_block(b, verbose and not compact) for b in blocks] + [FOOTER])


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
    parser.add_argument("--sections", help="comma-separated module names")
    parser.add_argument("--compact", action="store_true")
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
                print(render(record, args.sections.split(",") if args.sections else None, compact=args.compact, verbose=args.verbose, omit_empty=args.omit_empty))
        finally:
            if args.command == "render" and args.path:
                stream.close()
    except (OSError, ValueError) as err:
        parser.exit(1, str(err) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
