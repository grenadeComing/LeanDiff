"""English presentation of frozen-v2 evidence. The input record is read-only."""
import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

SECTIONS = ("verdict", "truth", "relation", "difference", "residual", "structure")
MARK = "✓"
LEGEND = "✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions."
COMPACT_LEGEND = "✓ = checked by the Lean kernel."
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
    return (isinstance(cert, dict) and cert.get("kernel_verified") is True
            and bool(cert.get("cert_kind")) and bool(cert.get("theorem_type")))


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
    text = str(value or "").replace("S₁", "A").replace("S₂", "B").replace(MARK, "")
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
class Line:
    text: str
    proofs: tuple = ()
    attached: bool = False   # A formula or assignment cited by a checked finding.
    context: bool = False    # A limitation that qualifies this particular finding.


@dataclass
class Block:
    title: str
    lines: list = field(default_factory=list)
    details: dict = field(default_factory=dict)

    def claim(self, text, *proofs):
        if not proofs or not all(verified(p) for p in proofs):
            raise ValueError("a marked finding requires its recorded certificates")
        self.lines.append(Line(text, tuple(proofs)))

    def note(self, text):
        self.lines.append(Line(text))

    def evidence(self):
        return any(line.proofs for line in self.lines)


def first_cert(*items):
    return next((p for p in items if verified(p)), None)


def side_cert(side):
    return first_cert(side.get("certificate"), side.get("vacuity_certificate"))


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
        if state == "VACUOUS_TRUE":
            cert = first_cert(side.get("vacuity_certificate"))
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
        block.claim(text, cert)
    return block


def relation(r):
    l = r.get("logical_relation") or {}
    b = Block("Relation", details=dict(l))
    if not l:
        b.note("Undecided: no logical relation recorded.")
        return b
    a, other = sides(r)
    states = [side.get("status") if side_cert(side) else None for side in (a, other)]
    both_true = all(x in ("VACUOUS_TRUE", "PROVED_TRUE") for x in states)
    both_false = states == ["REFUTED_FALSE", "REFUTED_FALSE"]
    cert_iff = first_cert(l.get("equiv_cert"))
    trivial_pair = (both_true or both_false) and l.get("a_implies_b_by_truth") and l.get("b_implies_a_by_truth")
    if trivial_pair:
        reason = "true" if both_true else "false"
        scope = " as universal statements" if any(s.get("universe_specialized") for s in (a, other)) else ""
        # These flags report a logical consequence. They are not an Iff certificate.
        b.note(f"A ↔ B holds trivially because both are {reason}{scope}.")
    for key, arrow, src, dst, names in (("a_implies_b", "A → B", 0, 1, ("A", "B")),
                                        ("b_implies_a", "B → A", 1, 0, ("B", "A"))):
        cert = first_cert(l.get(key + "_cert"))
        reason = ""
        if l.get(key + "_by_truth") and not trivial_pair:
            if states[src] == "REFUTED_FALSE":
                reason = names[0] + " is false" + scope_note((a, other)[src])
            elif states[dst] in ("PROVED_TRUE", "VACUOUS_TRUE"):
                reason = names[1] + " is true"
        if cert:
            scope = " with a universe-specialized premise" if cert.get("cert_kind") == "one_way_level_specialized_imp" else ""
            b.claim(arrow + " proved" + scope + (" (also holds trivially because " + reason + ")" if reason else ""), cert)
        elif reason:
            b.note(f"{arrow} holds trivially because {reason}.")
        elif l.get(key) == "DISPROVED" and l.get("status") == "INEQUIVALENT" and verified(l.get("certificate")):
            b.claim(arrow + " fails" + (" at the certified universe specialization" if (a, other)[dst].get("universe_specialized") else ""),
                    l["certificate"])
        elif not trivial_pair and not cert_iff:
            b.note(arrow + " open.")
    if cert_iff:
        b.claim("A ↔ B has a direct proof", cert_iff)
    else:
        b.note("No direct proof of A ↔ B at general universes was found." if r.get("level_specialized_equiv")
               else "No direct proof of A ↔ B was found.")
    if r.get("level_specialized_equiv"):
        cert = first_cert(r.get("level_specialized_equiv_cert"))
        if cert:
            b.claim("A ↔ B holds at a universe specialization", cert)
            b.details["level_specialized_equiv_cert"] = cert
        elif r.get("has_level_specialized_equiv_cert") and r.get("level_specialized_equiv_cert_kind") == "level_specialized_equiv":
            # Batch output exports certificate presence and kind, not its theorem text.
            b.note("A universe-specialized equivalence certificate is recorded separately.")
    warning = l.get("advisory_warning")
    if warning:
        messages = {
            "The equivalence certificate compares the closed propositions.":
                "The proof compares A and B as whole statements.",
            "Equivalence uses proofs of aligned components.":
                "The proof compares the premises and conclusions after matching the variables.",
            "Both statements have refutation certificates and a direct equivalence proof.":
                "Both statements are false. There is also a direct proof of their equivalence.",
            "Both statements hold. The structural layer records a witness for each admissible correspondence.":
                "Both statements are true. An example shows a difference for every way of matching their variables.",
        }
        b.note("Caution: " + messages.get(warning, "The proof has an additional note in the verbose report."))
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
        if w.get("abstracted_term"):
            witness += " (abstracted term: " + code(w["abstracted_term"]) + ")"
        result.append(Finding(kind, phrase, cert, index, target != "ABSTRACT_SUBJECT_BOUND", witness, yes,
                              target in ("ASSUMPTIONS", "CONCLUSIONS_ON_SHARED")))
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
    residual_proofs = exact_difference_proofs(s.get("residual") or r.get("residual") or {}, "CONTRACT")
    unlocalized = residual_proofs and not any(f.localizes for f in align.findings)
    if unlocalized:
        b.claim("A difference is certified (see Residual) but was not localized to premises or conclusions.", *residual_proofs)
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
            if not statements and kind != "contract" and not (has_exact or unlocalized or contract_difference):
                subject = "Premises" if kind == "premise" else "Conclusions"
                b.note(subject + ": no difference found.")
            for phrase, fs in statements:
                b.claim(align.describe(phrase, fs), *(f.proof for f in fs))
                # One concrete example per direction and scope; verbose retains every matching.
                seen = set()
                for f in fs:
                    if f.witness and f.direction not in seen:
                        b.lines.append(Line("  " + f.witness + ".", (f.proof,), attached=True))
                        seen.add(f.direction)
        if align.count > 1 and any(not align.covers_all(fs) for fs in phrases.values()):
            b.note("Counts are per finding. Each matching is counted once per line.")
        if align.count > 1 and align.undecided and not align.findings:
            b.note(f"{len(align.undecided)} of {align.count} examined variable matchings remain undecided.")
        if align.complete is False and not align.findings:
            b.note("Variable matching stopped at the search budget.")
    warning = split_limit(s)
    if warning:
        b.lines.append(Line(warning, context=True))
    return b


def recorded_residual_refutation(rr):
    """Require the reported domain outcome and a proof of the corresponding negation."""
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


def residual(r):
    s = r.get("structural_diff") or {}
    rr = s.get("residual") or r.get("residual") or {}
    b = Block("Residual", details=rr)
    if rr.get("status") == "TRIVIAL_TRUE":
        b.note("Not applicable: equivalence is already established.")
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
    b.lines.append(Line("R: " + code(stmt), attached=True))
    if exact and kind in terms:
        b.claim(terms[kind][0].upper() + terms[kind][1:] + " exactly when R holds", exact)
    if suff and not (exact and kind == "CLOSED_IFF"):
        b.claim("R is sufficient for A ↔ B" if exact else "R is only sufficient for A ↔ B", suff)
    if not recorded_residual_refutation(rr):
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
        text += "; R being false does not settle A ↔ B"
    b.claim(text, *proofs)
    return b


def structure(r):
    s = r.get("structural_diff") or {}
    obs = s.get("observation") or {}
    b = Block("Structure", details=obs)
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
    "EQUIVALENT": "A ↔ B proved", "BOTH_TRUE": "A and B are both true",
    "BOTH_FALSIFIED": "A and B are both false", "LEFT_FALSIFIED": "A is false", "RIGHT_FALSIFIED": "B is false",
    "LEFT_TRUE_RIGHT_FALSE": "A is true and B is false", "RIGHT_TRUE_LEFT_FALSE": "A is false and B is true",
    "VACUOUS_LEFT": "A is vacuously true", "VACUOUS_RIGHT": "B is vacuously true",
    "VACUOUS_BOTH": "A and B are both vacuously true",
    "BOTH_DIRECTIONS_PROVED": "Both directions hold within their respective universe scopes",
    "IMPLIES_LEFT_ONLY": "A → B proved", "IMPLIES_RIGHT_ONLY": "B → A proved",
}


def verdict(r, align):
    tag = r.get("verdict")
    logical = r.get("logical_relation") or {}
    a, other = sides(r)
    pair_cert = first_cert(logical.get("certificate"), r.get("kernel_cert"))
    proof = {
        "EQUIVALENT": first_cert(logical.get("equiv_cert")),
        "IMPLIES_LEFT_ONLY": first_cert(logical.get("a_implies_b_cert")),
        "IMPLIES_RIGHT_ONLY": first_cert(logical.get("b_implies_a_cert")),
        "LEFT_FALSIFIED": side_cert(a), "RIGHT_FALSIFIED": side_cert(other),
        "VACUOUS_LEFT": first_cert(a.get("vacuity_certificate")),
        "VACUOUS_RIGHT": first_cert(other.get("vacuity_certificate")),
    }.get(tag, pair_cert)
    proof = first_cert(r.get("kernel_cert"), proof) if r.get("has_cert") is not False else None
    b = Block("Verdict", details={"verdict": tag, "method": r.get("method"),
              "certificate": logical.get("certificate") or proof})
    if tag in VERDICTS and proof:
        text = VERDICTS[tag]
        if tag in ("IMPLIES_LEFT_ONLY", "IMPLIES_RIGHT_ONLY"):
            if proof.get("cert_kind") == "one_way_level_specialized_imp":
                text += " with a universe-specialized premise"
        elif "FALS" in tag or tag.endswith("TRUE_LEFT_FALSE"):
            scoped = [name for (_,name),side in zip(SIDES,(a,other)) if side.get("universe_specialized")]
            if scoped:
                text += " (universe specialization for " + " and ".join(scoped) + ")"
        if tag in ("LEFT_FALSIFIED", "RIGHT_FALSIFIED"):
            text += source_note(a if tag == "LEFT_FALSIFIED" else other)
        b.claim(text, proof)
        if tag.startswith("IMPLIES_"):
            b.note("B → A open." if tag == "IMPLIES_LEFT_ONLY" else "A → B open.")
    else:
        b.note("Undecided as whole statements.")
    s = r.get("structural_diff") or {}
    rr = s.get("residual") or r.get("residual") or {}
    whole = exact_difference_proofs(rr, "CLOSED_IFF")
    components = exact_difference_proofs(rr, "CONTRACT")
    if whole:
        if tag not in VERDICTS or not proof:
            b.lines.clear()
        b.claim("A and B are not equivalent", *whole)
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
                b.claim(align.describe(phrase, fs), *(f.proof for f in fs))
                break
        else:
            if components:
                b.claim("The aligned premises and conclusions differ", *components)
            elif s.get("observation"):
                b.note("A and B could not be aligned." if s["observation"].get("reason") != "alignment_not_attempted"
                       else "Matching was not attempted.")
    if len(b.lines) > 1 and b.lines[-1].proofs and split_limit(s):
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


def report_blocks(record, sections=SECTIONS):
    selected = {sections} if isinstance(sections, str) else set(sections)
    if selected - set(SECTIONS):
        raise ValueError("unknown sections: " + ", ".join(sorted(selected - set(SECTIONS))))
    r = {snake_key(k): normalize(v) for k,v in record.items() if snake_key(k) in KEYS}
    align = analyze_alignment(r) if selected.intersection(("verdict", "difference")) else None
    builders = {"verdict": lambda: verdict(r, align), "truth": lambda: truth(r),
                "relation": lambda: relation(r), "difference": lambda: difference(r, align),
                "residual": lambda: residual(r), "structure": lambda: structure(r)}
    return [builders[k]() for k in SECTIONS if k in selected]


def format_block(block, compact, verbose):
    lines = []
    evidence = block.evidence()
    for item in block.lines:
        if compact and not (item.proofs or (item.attached and evidence)):
            continue
        text = item.text
        if item.proofs and not item.attached:
            # Scope limitations accompany the claim even when a compact prompt hides descriptive rows.
            if compact:
                limits = [l.text.rstrip(".") for l in block.lines if l.context]
                if limits:
                    text += " (" + "; ".join(limits) + ")"
            text += " " + MARK
        lines.append(text)
    if not lines and not verbose:
        return ""
    if verbose and block.details:
        raw = json.dumps(block.details, ensure_ascii=False, sort_keys=True, indent=2)
        raw = re.sub(r"[\u3400-\u9fff]", lambda m: f"\\u{ord(m[0]):04x}", raw)
        lines.append("Recorded details:\n" + chr(96) * 3 + "json\n" + raw + "\n" + chr(96) * 3)
    if block.title == "Verdict":
        if len(lines) > 1 and lines[1] in ("B → A open.", "A → B open."):
            lines[:2] = [lines[0] + ", " + lines[1]]
        body = " ".join(line.rstrip(".") + "." for line in lines if not line.startswith("Recorded details:"))
        diagnostics = next((line for line in lines if line.startswith("Recorded details:")), "")
        return "Verdict: " + body.rstrip(".") + ("\n" + diagnostics if diagnostics else "")
    return block.title + "\n" + "\n".join("  " + line for line in lines)


def render(record, sections=SECTIONS, compact=False, verbose=False, omit_empty=False):
    """Present existing certificates. Compact output takes precedence over diagnostics."""
    if not isinstance(record, dict):
        raise ValueError("expected one JSON object")
    if record.get("status", "OK") != "OK":
        return "Input: " + input_status(str(record.get("status"))) + "; no result available."
    blocks = report_blocks(record, sections)
    parts = [format_block(b, compact, verbose and not compact) for b in blocks
             if not (omit_empty or compact) or b.evidence()]
    parts = [p for p in parts if p]
    if not parts:
        return ""
    return "\n\n".join(parts) + "\n\n" + (COMPACT_LEGEND if compact else LEGEND)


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
                print(render(record, args.sections.split(","), compact=args.compact, verbose=args.verbose, omit_empty=args.omit_empty))
        finally:
            if args.command == "render" and args.path:
                stream.close()
    except (OSError, ValueError) as err:
        parser.exit(1, str(err) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
