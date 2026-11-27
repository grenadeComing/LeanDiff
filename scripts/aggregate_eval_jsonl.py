#!/usr/bin/env python3
"""
Aggregate `stat-diff eval-jsonl` outputs (optionally paired with official `BEq+` JSONL).
Enforces four reporting invariants:
  1. Strictly separates Certified Hard Negative Evidence (L1 falsified/inequiv ∪ L2 separation ∪
     EXACT residual refuted) from One-Way Implication Only.
  2. Reports a symmetric 3-column comparison table (`Official BEq+ | lean-stat-diff (L1) | Union`)
     on the common-compiling intersection (`v4.8.0 OK ∩ v4.36.0 OK`).
  3. Separates built-in downstream `R` tactic results (`Control` vs `Treatment`) from `BEq+`.
  4. Reports standalone `Residual R` metrics (rule-table status/exactness/companions, certificates,
     EXACT refutations, AST size ratio distribution, and rule-table invariant verification).
"""

import argparse
import json
import math
import statistics
from collections import Counter

PROVED_INEQUIV_VERDICTS = {
    "LEFT_TRUE_RIGHT_FALSE",
    "RIGHT_TRUE_LEFT_FALSE",
}

VACUOUS_VERDICTS = {
    "VACUOUS_LEFT",
    "VACUOUS_RIGHT",
    "VACUOUS_BOTH",
}

REF_FALSIFIED_VERDICTS = {
    "LEFT_FALSIFIED",
    "RIGHT_TRUE_LEFT_FALSE",
    "BOTH_FALSIFIED",
}

FALSIFIED_VERDICTS = {
    "RIGHT_FALSIFIED",
    "LEFT_FALSIFIED",
    "BOTH_FALSIFIED",
}

PRED_FALSIFIED_VERDICTS = {
    "RIGHT_FALSIFIED",
    "LEFT_TRUE_RIGHT_FALSE",
    "BOTH_FALSIFIED",
}

REF_ONLY_FALSIFIED_VERDICTS = {
    "LEFT_FALSIFIED",
    "RIGHT_TRUE_LEFT_FALSE",
}

CONTRACT_EQUIV_CERTS = {
    "definitional_iff",
    "aligned_iff",
    "contract_equiv",
    "structural_iso_equiv",
}

STRICT_EXEMPT_EQUIV_CERTS = {
    "definitional_iff",
    "structural_iso_equiv",
}

LOGIC_ONLY_EQUIV_CERTS = {
    "pointwise_equiv",
    "skeleton_fol_equiv",
    "oracle_biconditional",
}

ONE_WAY_VERDICTS = {
    "IMPLIES_LEFT_ONLY",
    "IMPLIES_RIGHT_ONLY",
}

EXACT_RULE_CODES = {
    "R_FORALL_CONGR",
    "R_EXISTS_CONGR",
    "R_AND_CONGR",
    "R_OR_CONGR",
    "R_NOT_CONGR",
    "R_UNIT_NORM",
    "R_PRUNE_REFUTED_DISJUNCT",
    "R_CANCEL_EQUIV_COMPONENT",
    "R_CANCEL_SHARED_CONJUNCT",
    "R_FACTOR_SHARED_PREMISE",
    "R_DROP_PROVABLE_GUARD",
    "R_DROP_UNUSED_NONEMPTY_BINDER",
    "R_DROP_WITNESSED_GUARD_BINDER",
}


def get_dataset_correct(r: dict):
    if "dataset_correct" in r:
        return r["dataset_correct"]
    return r.get("human_equiv")


def is_l1_proved_inequiv(r: dict) -> bool:
    """Verified closed-proposition inequivalence (excludes unverified single-side vacuity)."""
    ov = r.get("overall_status")
    if ov is not None:
        return ov == "INEQUIVALENT" and bool(r.get("has_overall_cert")) and r.get("verdict") != "UNKNOWN"
    return r.get("verdict") in PROVED_INEQUIV_VERDICTS and bool(r.get("has_cert", True))


def is_pred_falsified_l1(r: dict) -> bool:
    v = r.get("verdict")
    if v in PRED_FALSIFIED_VERDICTS:
        return bool(r.get("has_cert", True))
    if v == "VACUOUS_LEFT":
        return is_l1_proved_inequiv(r)
    return False


def is_ref_only_falsified_l1(r: dict) -> bool:
    v = r.get("verdict")
    if v in REF_ONLY_FALSIFIED_VERDICTS:
        return bool(r.get("has_cert", True))
    if v == "VACUOUS_RIGHT":
        return is_l1_proved_inequiv(r)
    return False


def is_ref_falsified(r: dict) -> bool:
    v = r.get("verdict")
    if v in REF_FALSIFIED_VERDICTS:
        return bool(r.get("has_cert", True))
    if v == "VACUOUS_RIGHT":
        return is_l1_proved_inequiv(r)
    return False


def has_l1_hard_negative(r: dict) -> bool:
    v = r.get("verdict")
    return is_l1_proved_inequiv(r) or (v in FALSIFIED_VERDICTS and bool(r.get("has_cert", True)))


NON_SEPARATION_CONTRACT_RELS = {
    None,
    "NONE",
    "ALIGNED_EQUIVALENT",
    "LEFT_TIGHTER_SUBJECT_BOUND",
    "RIGHT_TIGHTER_SUBJECT_BOUND",
}


def has_l2_hard_separation(r: dict) -> bool:
    return r.get("contract_rel") not in NON_SEPARATION_CONTRACT_RELS and bool(r.get("has_contract_cert"))


def has_exact_res_refutation(r: dict) -> bool:
    return (
        r.get("residual_status") == "REDUCED"
        and r.get("residual_exactness") == "EXACT"
        and bool(r.get("residual_refuted"))
        and r.get("residual_refute_status") != "REFUTED_OFF_DOMAIN"
        and bool(r.get("has_residual_refute_cert"))
    )


def is_strict_excluded_equiv(r: dict) -> bool:
    """10-A strict regime: exclude non-definitional, non-structural-isomorphism EQUIVALENT rows with any_side_proved."""
    return (
        r.get("verdict") == "EQUIVALENT"
        and r.get("cert_kind") not in STRICT_EXEMPT_EQUIV_CERTS
        and bool(r.get("any_side_proved"))
    )


def has_hard_negative_evidence(r: dict) -> bool:
    return has_l1_hard_negative(r) or has_l2_hard_separation(r) or has_exact_res_refutation(r)


def pct(n: int, d: int) -> str:
    return f"{(100.0 * n / d):.1f}%" if d > 0 else "N/A"


def exact_mcnemar_p(b: int, c: int) -> float:
    n = b + c
    if n == 0:
        return 1.0
    m = min(b, c)
    if n <= 1000:
        tail = sum(math.comb(n, i) for i in range(m + 1)) * (0.5 ** n)
    else:
        log2 = math.log(2.0)
        tail = sum(
            math.exp(math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) - n * log2)
            for i in range(m + 1)
        )
    return min(1.0, 2.0 * tail)


def prf1(tp: int, fp: int, pos_total: int) -> tuple[float, float, float]:
    prec = (100.0 * tp / (tp + fp)) if (tp + fp) > 0 else 0.0
    rec = (100.0 * tp / pos_total) if pos_total > 0 else 0.0
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
    return prec, rec, f1


def bucket_counts(sub: list[dict]) -> dict:
    ok = [r for r in sub if r.get("status") == "OK"]
    pred_err = [r for r in sub if r.get("status") == "PRED_COMPILE_ERROR"]
    ref_skip = [r for r in sub if r.get("status") in ("REF_ENV_SKIPPED", "COMPILE_SKIPPED")]
    crashed = [r for r in sub if r.get("status") == "PROCESS_CRASHED"]

    def is_equiv_row(r: dict) -> bool:
        ov = r.get("overall_status")
        if ov is not None:
            return ov == "EQUIVALENT" and bool(r.get("has_overall_cert", r.get("has_cert")))
        return r.get("verdict") == "EQUIVALENT"

    eq = [r for r in ok if is_equiv_row(r)]
    eq_strict = [r for r in eq if not is_strict_excluded_equiv(r)]
    eq_strict_excluded = [r for r in eq if is_strict_excluded_equiv(r)]
    eq_exempt_flagged = [
        r for r in eq
        if r.get("cert_kind") in STRICT_EXEMPT_EQUIV_CERTS and bool(r.get("any_side_proved"))
    ]
    eq_contract = [r for r in eq if r.get("cert_kind") in CONTRACT_EQUIV_CERTS]
    eq_logic = [r for r in eq if r.get("cert_kind") not in CONTRACT_EQUIV_CERTS]

    hard_neg = [r for r in ok if has_hard_negative_evidence(r)]
    # Mutually exclusive 3-way partition of `hard_neg`
    hn_pred = [r for r in hard_neg if is_pred_falsified_l1(r)]
    hn_ref = [r for r in hard_neg if is_ref_only_falsified_l1(r)]
    hn_struct = [r for r in hard_neg if not has_l1_hard_negative(r)]

    l1_ineq = [r for r in ok if is_l1_proved_inequiv(r)]
    l1_fals = [r for r in ok if r.get("verdict") in FALSIFIED_VERDICTS]
    l2_sep = [r for r in ok if has_l2_hard_separation(r)]
    exact_ref = [r for r in ok if has_exact_res_refutation(r)]
    one_way_all = [r for r in ok if r.get("verdict") in ONE_WAY_VERDICTS]
    one_way_only = [r for r in one_way_all if not has_hard_negative_evidence(r)]
    unk_open = [r for r in ok if r.get("verdict") == "UNKNOWN" and not has_hard_negative_evidence(r)]
    vac_all = [r for r in ok if r.get("verdict") in VACUOUS_VERDICTS]
    vac_non_hn = [r for r in vac_all if not has_hard_negative_evidence(r)]

    return {
        "total": len(sub),
        "ok": len(ok),
        "pred_err": len(pred_err),
        "ref_skip": len(ref_skip),
        "crashed": len(crashed),
        "eq": eq,
        "eq_strict": eq_strict,
        "eq_strict_excluded": eq_strict_excluded,
        "eq_exempt_flagged": eq_exempt_flagged,
        "eq_contract": eq_contract,
        "eq_logic": eq_logic,
        "hard_neg": hard_neg,
        "hn_pred": hn_pred,
        "hn_ref": hn_ref,
        "hn_struct": hn_struct,
        "l1_ineq": l1_ineq,
        "l1_fals": l1_fals,
        "l2_sep": l2_sep,
        "exact_ref": exact_ref,
        "one_way_all": one_way_all,
        "one_way_only": one_way_only,
        "unk_open": unk_open,
        "vac_all": vac_all,
        "vac_non_hn": vac_non_hn,
        "other": [r for r in ok if r.get("verdict") == "VACUOUS_BOTH"],
        "hazards": [r for r in ok if r.get("junk_hazards_pred") or r.get("junk_hazards_ref")],
    }


def check_rule_invariant_python(r: dict) -> bool:
    if r.get("status") != "OK":
        return True
    rs = r.get("residual_status")
    if rs != "REDUCED":
        return r.get("residual_exactness") is None and r.get("compact_lossy_stmt") is None
    ops = r.get("residual_ops") or []
    ex = r.get("residual_exactness")
    if not ops or not r.get("has_residual_suff_cert"):
        return False
    all_ex = all(op in EXACT_RULE_CODES for op in ops)
    # Note: alignmentComplete=false forces LOSSY even if rules are exact
    if ex == "EXACT":
        if not all_ex or not r.get("has_residual_exact_cert"):
            return False
    elif ex == "LOSSY":
        if r.get("has_residual_exact_cert"):
            return False
    else:
        return False
    if r.get("compact_lossy_stmt") is not None:
        cops = r.get("compact_lossy_ops") or []
        if ex != "EXACT" or not r.get("has_compact_lossy_cert") or not cops:
            return False
    ref_status = r.get("residual_refute_status")
    if ref_status == "REFUTED_OFF_DOMAIN":
        if bool(r.get("residual_refuted")) or ex != "EXACT" or not r.get("has_residual_refute_cert"):
            return False
    elif ref_status == "REFUTED_IN_DOMAIN":
        if not bool(r.get("residual_refuted")) or ex != "EXACT" or not r.get("has_residual_refute_cert"):
            return False
    return True


def print_three_col_section(sd_rows: list[dict], beq_map: dict[str, dict]) -> None:
    common = [
        (r, beq_map[r["sample_id"]])
        for r in sd_rows
        if r["sample_id"] in beq_map
        and r.get("status") == "OK"
        and beq_map[r["sample_id"]].get("v480_ref_pred_well_typed") is True
    ]
    beq_ok_cnt = sum(1 for r in sd_rows if beq_map.get(r["sample_id"], {}).get("v480_ref_pred_well_typed") is True)
    sd_ok_cnt = sum(1 for r in sd_rows if r.get("status") == "OK")

    c_true = [(sd, bq) for sd, bq in common if get_dataset_correct(sd) is True]
    c_false = [(sd, bq) for sd, bq in common if get_dataset_correct(sd) is False]

    bq_t_eq = sum(1 for _, bq in c_true if bq.get("official_beq_plus_raw"))
    sd_t_eq = sum(1 for sd, _ in c_true if sd.get("verdict") == "EQUIVALENT")
    un_t_eq = sum(1 for sd, bq in c_true if bq.get("official_beq_plus_raw") or sd.get("verdict") == "EQUIVALENT")
    both_t_eq = sum(1 for sd, bq in c_true if bq.get("official_beq_plus_raw") and sd.get("verdict") == "EQUIVALENT")
    only_bq = bq_t_eq - both_t_eq
    only_sd = sd_t_eq - both_t_eq
    sd_t_eq_strict = sum(1 for sd, _ in c_true if sd.get("verdict") == "EQUIVALENT" and not is_strict_excluded_equiv(sd))
    un_t_eq_strict = sum(
        1 for sd, bq in c_true
        if bq.get("official_beq_plus_raw") or (sd.get("verdict") == "EQUIVALENT" and not is_strict_excluded_equiv(sd))
    )
    sd_t_plus_r = sum(
        1 for sd, _ in c_true if sd.get("verdict") == "EQUIVALENT" or sd.get("downstream_residual_solved") is True
    )

    bq_f_fp = [sd for sd, bq in c_false if bq.get("official_beq_plus_raw")]
    sd_f_fp = [sd for sd, _ in c_false if sd.get("verdict") == "EQUIVALENT"]
    sd_f_fp_strict = [sd for sd in sd_f_fp if not is_strict_excluded_equiv(sd)]
    un_f_fp = [sd for sd, bq in c_false if bq.get("official_beq_plus_raw") or sd.get("verdict") == "EQUIVALENT"]
    un_f_fp_strict = [
        sd for sd, bq in c_false
        if bq.get("official_beq_plus_raw") or (sd.get("verdict") == "EQUIVALENT" and not is_strict_excluded_equiv(sd))
    ]

    sd_f_hn = sum(1 for sd, _ in c_false if has_hard_negative_evidence(sd))
    sd_f_ow_only = sum(1 for sd, _ in c_false if sd.get("verdict") in ONE_WAY_VERDICTS and not has_hard_negative_evidence(sd))

    bq_rows_all = [beq_map[r["sample_id"]] for r in sd_rows if r["sample_id"] in beq_map]
    to_any_all = sum(1 for bq in bq_rows_all if bq.get("timed_out"))
    to_fail_all = sum(1 for bq in bq_rows_all if bq.get("timed_out_failed"))
    to_fail_common_t = sum(1 for _, bq in c_true if bq.get("timed_out_failed"))
    to_fail_common_f = sum(1 for _, bq in c_false if bq.get("timed_out_failed"))

    def fmt_cnt(n: int, d: int) -> str:
        return f"{n} ({pct(n, d)})"

    bq_all_wt = [beq_map[r["sample_id"]] for r in sd_rows if beq_map.get(r["sample_id"], {}).get("v480_ref_pred_well_typed") is True]
    bq_all_t_eq = sum(1 for bq in bq_all_wt if bq.get("dataset_correct") is True and bq.get("official_beq_plus_raw"))
    bq_all_f_fp = sum(1 for bq in bq_all_wt if bq.get("dataset_correct") is False and bq.get("official_beq_plus_raw"))

    # End-to-end metrics over ALL rows (matching by sample_id across the entire split)
    all_paired = [(sd, beq_map.get(sd["sample_id"], {})) for sd in sd_rows]
    all_true = [(sd, bq) for sd, bq in all_paired if get_dataset_correct(sd) is True]
    all_false = [(sd, bq) for sd, bq in all_paired if get_dataset_correct(sd) is False]

    def is_sd_eq(sd: dict) -> bool:
        return sd.get("status") == "OK" and sd.get("verdict") == "EQUIVALENT"

    def is_bq_eq(bq: dict) -> bool:
        return bq.get("v480_ref_pred_well_typed") is True and bool(bq.get("official_beq_plus_raw"))

    all_bq_t = sum(1 for _, bq in all_true if is_bq_eq(bq))
    all_sd_t = sum(1 for sd, _ in all_true if is_sd_eq(sd))
    all_un_t = sum(1 for sd, bq in all_true if is_bq_eq(bq) or is_sd_eq(sd))
    all_both_t = sum(1 for sd, bq in all_true if is_bq_eq(bq) and is_sd_eq(sd))
    all_only_bq = all_bq_t - all_both_t
    all_only_sd = all_sd_t - all_both_t

    all_bq_f = sum(1 for _, bq in all_false if is_bq_eq(bq))
    all_sd_f = sum(1 for sd, _ in all_false if is_sd_eq(sd))
    all_un_f = sum(1 for sd, bq in all_false if is_bq_eq(bq) or is_sd_eq(sd))

    p_common = exact_mcnemar_p(only_sd, only_bq)
    p_all = exact_mcnemar_p(all_only_sd, all_only_bq)

    c_bq_p, _, c_bq_f1 = prf1(bq_t_eq, len(bq_f_fp), len(c_true))
    c_sd_p, _, c_sd_f1 = prf1(sd_t_eq, len(sd_f_fp), len(c_true))
    c_un_p, _, c_un_f1 = prf1(un_t_eq, len(un_f_fp), len(c_true))

    a_bq_p, _, a_bq_f1 = prf1(all_bq_t, all_bq_f, len(all_true))
    a_sd_p, _, a_sd_f1 = prf1(all_sd_t, all_sd_f, len(all_true))
    a_un_p, _, a_un_f1 = prf1(all_un_t, all_un_f, len(all_true))

    all_sd_t_strict = sum(1 for sd, _ in all_true if is_sd_eq(sd) and not is_strict_excluded_equiv(sd))
    all_sd_f_strict = sum(1 for sd, _ in all_false if is_sd_eq(sd) and not is_strict_excluded_equiv(sd))
    c_sd_strict_p, _, c_sd_strict_f1 = prf1(sd_t_eq_strict, len(sd_f_fp_strict), len(c_true))
    a_sd_strict_p, _, a_sd_strict_f1 = prf1(all_sd_t_strict, all_sd_f_strict, len(all_true))

    print("-" * 88)
    print(f"  HEAD-TO-HEAD VS OFFICIAL BEq+ (Lean v4.8.0 OK={beq_ok_cnt}/{len(sd_rows)}, Lean v4.36.0 OK={sd_ok_cnt}/{len(sd_rows)}, Common OK={len(common)}):")
    print(f"  Common-OK Split: dataset_correct=True: {len(c_true)}, dataset_correct=False: {len(c_false)}")
    print("-" * 88)
    print(f"  {'Metric (on Common OK)':<42} | {'Official BEq+':>13} | {'lean-stat-diff':>14} | {'Union':>12}")
    print("-" * 88)
    print(f"  {'True (n=' + str(len(c_true)) + '): Equivalent (L1 / BEq+)':<42} | {fmt_cnt(bq_t_eq, len(c_true)):>13} | {fmt_cnt(sd_t_eq, len(c_true)):>14} | {fmt_cnt(un_t_eq, len(c_true)):>12}")
    print(f"  {'True: Unique vs Overlap (Only / Both)':<42} | {'only=' + str(only_bq):>13} | {'only=' + str(only_sd):>14} | {'both=' + str(both_t_eq):>12}")
    print(f"  {'False (n=' + str(len(c_false)) + '): False-Positive Equivalent':<42} | {fmt_cnt(len(bq_f_fp), len(c_false)):>13} | {fmt_cnt(len(sd_f_fp), len(c_false)):>14} | {fmt_cnt(len(un_f_fp), len(c_false)):>12}")
    print(f"  {'Precision / F1 (Common OK)':<42} | {f'{c_bq_p:.1f}/{c_bq_f1:.1f}':>13} | {f'{c_sd_p:.1f}/{c_sd_f1:.1f}':>14} | {f'{c_un_p:.1f}/{c_un_f1:.1f}':>12}")
    print(f"  {'False: Certified Hard Negative Evidence':<42} | {fmt_cnt(0, len(c_false)):>13} | {fmt_cnt(sd_f_hn, len(c_false)):>14} | {fmt_cnt(sd_f_hn, len(c_false)):>12}")
    print(f"  {'False: One-Way Implication Only':<42} | {'-':>13} | {fmt_cnt(sd_f_ow_only, len(c_false)):>14} | {'-':>12}")
    print(f"  [Test] Exact two-sided McNemar on Common-OK True (only_sd={only_sd} vs only_beq={only_bq}): p={p_common:.4g}")
    print(f"  [Strict 10-A Common OK] True={fmt_cnt(sd_t_eq_strict, len(c_true))}, False_FP={fmt_cnt(len(sd_f_fp_strict), len(c_false))}, Prec/F1={c_sd_strict_p:.1f}/{c_sd_strict_f1:.1f} | Union Strict True={fmt_cnt(un_t_eq_strict, len(c_true))}, False_FP={fmt_cnt(len(un_f_fp_strict), len(c_false))}")
    print("-" * 88)
    print(f"  {'Metric (End-to-End All n=' + str(len(all_paired)) + ')':<42} | {'Official BEq+':>13} | {'lean-stat-diff':>14} | {'Union':>12}")
    print("-" * 88)
    print(f"  {'All True (n=' + str(len(all_true)) + '): Equivalent Recall':<42} | {fmt_cnt(all_bq_t, len(all_true)):>13} | {fmt_cnt(all_sd_t, len(all_true)):>14} | {fmt_cnt(all_un_t, len(all_true)):>12}")
    print(f"  {'All False (n=' + str(len(all_false)) + '): False-Positive Equiv':<42} | {fmt_cnt(all_bq_f, len(all_false)):>13} | {fmt_cnt(all_sd_f, len(all_false)):>14} | {fmt_cnt(all_un_f, len(all_false)):>12}")
    print(f"  {'Precision / F1 (All Rows)':<42} | {f'{a_bq_p:.1f}/{a_bq_f1:.1f}':>13} | {f'{a_sd_p:.1f}/{a_sd_f1:.1f}':>14} | {f'{a_un_p:.1f}/{a_un_f1:.1f}':>12}")
    print(f"  [Strict 10-A End-to-End All] True={fmt_cnt(all_sd_t_strict, len(all_true))}, False_FP={fmt_cnt(all_sd_f_strict, len(all_false))}, Prec/F1={a_sd_strict_p:.1f}/{a_sd_strict_f1:.1f}")
    print(f"  [Test] Exact two-sided McNemar on All True (only_sd={all_only_sd} vs only_beq={all_only_bq}): p={p_all:.4g}")
    print("-" * 88)
    print(f"  [Note] lean-stat-diff L1 + Built-in Downstream R on True (Common OK): {sd_t_plus_r} / {len(c_true)} ({pct(sd_t_plus_r, len(c_true))})")
    print(f"  [Note] Official BEq+ across all v4.8.0 OK ({len(bq_all_wt)} rows): True Equiv={bq_all_t_eq}, False FP={bq_all_f_fp}")
    print(f"  [Note] Official BEq+ Timeouts: total rows w/ timeout={to_any_all}/{len(bq_rows_all)}, timed_out_failed={to_fail_all} (Common True={to_fail_common_t}, Common False={to_fail_common_f})")
    if bq_f_fp:
        print(f"  [!] BEq+ FP Equivalent on False: {[r.get('sample_id') for r in bq_f_fp]}")
    if sd_f_fp:
        print(f"  [!] lean-stat-diff FP Equivalent on False (Common OK): {[(r.get('sample_id'), r.get('problem_id')) for r in sd_f_fp]}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("stat_diff_jsonl", nargs="+", help="One or more `stat-diff eval-jsonl` files")
    ap.add_argument("--beq-jsonl", default=None, help="Optional `official_beq_plus_*.jsonl` for 3-column comparison")
    args = ap.parse_args()

    rows: list[dict] = []
    seen_ids: set[str] = set()
    for path in args.stat_diff_jsonl:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                t = line.strip()
                if not t:
                    continue
                r = json.loads(t)
                sid = r.get("sample_id")
                if sid not in seen_ids:
                    seen_ids.add(sid)
                    rows.append(r)

    total = len(rows)
    if total == 0:
        print("No records found.")
        return

    ok = [r for r in rows if r.get("status") == "OK"]
    pred_err = [r for r in rows if r.get("status") == "PRED_COMPILE_ERROR"]
    ref_skip = [r for r in rows if r.get("status") in ("REF_ENV_SKIPPED", "COMPILE_SKIPPED")]
    crashed = [r for r in rows if r.get("status") == "PROCESS_CRASHED"]
    rt_fallback = [r for r in ok if r.get("method") == "runtime-fallback"]
    inv_violations = [r.get("sample_id") for r in ok if not check_rule_invariant_python(r)]

    print("=" * 88)
    print(f"EVALUATION SUMMARY (`v2.2` Two-Layer Sync-Kernel + Rule-Table Residual R) — {total} rows")
    print("=" * 88)
    print(f"  Compiled Both (OK)       : {len(ok)} / {total} ({pct(len(ok), total)})")
    print(f"  PRED_COMPILE_ERROR       : {len(pred_err)} / {total} ({pct(len(pred_err), total)})")
    print(f"  REF_ENV_SKIPPED          : {len(ref_skip)} / {total} ({pct(len(ref_skip), total)})")
    print(f"  PROCESS_CRASHED          : {len(crashed)} / {total} ({pct(len(crashed), total)})")
    print(f"  Runtime Fallback / InvErr: runtime-fallback={len(rt_fallback)}, invariant_violations={len(inv_violations)}")

    if ok:
        avg_ms = sum(r.get("elapsed_ms", 0) for r in ok) / len(ok)
        tot_ms = sum(r.get("elapsed_ms", 0) for r in ok)
        non_unk = [r for r in ok if r.get("verdict") != "UNKNOWN"]
        certified = [r for r in non_unk if r.get("has_cert")]
        non_none_c = [r for r in ok if r.get("contract_rel") not in (None, "NONE")]
        certified_c = [r for r in non_none_c if r.get("has_contract_cert")]
        print(f"  Layer 1 Non-UNKNOWN Cert : {len(certified)} / {len(non_unk)} (target = 100%)")
        print(f"  Layer 2 Contract Cert    : {len(certified_c)} / {len(non_none_c)} (target = 100%)")
        print(f"  Latency (OK pairs)       : {tot_ms} ms total ({avg_ms:.0f} ms / pair)")

    for label_val, title in [(False, "dataset_correct = FALSE"), (True, "dataset_correct = TRUE")]:
        sub = [r for r in rows if get_dataset_correct(r) is label_val]
        if not sub:
            continue
        b = bucket_counts(sub)
        n_all, n_ok = b["total"], b["ok"]
        print("-" * 88)
        print(f"  {title} (All={n_all}, OK={n_ok}, PRED_ERR={b['pred_err']}, REF_SKIP={b['ref_skip']}, CRASHED={b['crashed']}):")
        print(f"    EQUIVALENT [宽松/Lenient] : {len(b['eq']):4d} | All: {pct(len(b['eq']), n_all):>6s} | OK: {pct(len(b['eq']), n_ok):>6s}")
        print(f"    EQUIVALENT [严格/Strict]  : {len(b['eq_strict']):4d} | All: {pct(len(b['eq_strict']), n_all):>6s} | OK: {pct(len(b['eq_strict']), n_ok):>6s} (excluded non-def/non-iso flagged={len(b['eq_strict_excluded'])}; retained def/iso flagged={len(b['eq_exempt_flagged'])})")
        print(f"      ├─ Contract/Struct Cert : {len(b['eq_contract']):4d}")
        print(f"      └─ Logic-Only Bicond    : {len(b['eq_logic']):4d}")
        if b["eq"]:
            print("      Equiv cert_kind counts  :", dict(Counter(r.get("cert_kind") for r in b["eq"])))
        if b["eq_strict_excluded"]:
            print("      10-A Strict-Excluded    :", [(r.get("sample_id"), r.get("problem_id"), r.get("cert_kind")) for r in b["eq_strict_excluded"]])
        print(f"    CERTIFIED_HARD_NEGATIVE   : {len(b['hard_neg']):4d} | All: {pct(len(b['hard_neg']), n_all):>6s} | OK: {pct(len(b['hard_neg']), n_ok):>6s}")
        print("      [Disjoint 3-Way Partition]")
        print(f"      ├─ [1a] Pred Falsified  : {len(b['hn_pred']):4d} | All: {pct(len(b['hn_pred']), n_all):>6s} | OK: {pct(len(b['hn_pred']), n_ok):>6s}")
        print(f"      ├─ [1b] Ref-Only Fals   : {len(b['hn_ref']):4d} | All: {pct(len(b['hn_ref']), n_all):>6s} | OK: {pct(len(b['hn_ref']), n_ok):>6s}")
        print(f"      └─ [2 ] Struct Diff Only: {len(b['hn_struct']):4d} | All: {pct(len(b['hn_struct']), n_all):>6s} | OK: {pct(len(b['hn_struct']), n_ok):>6s}")
        print("      [Per-Source Overlap Counts]")
        print(f"      ├─ L1 PROVED_INEQUIV    : {len(b['l1_ineq']):4d}")
        print(f"      ├─ L1 FALSIFIED         : {len(b['l1_fals']):4d}")
        print(f"      ├─ L2 CONTRACT_SEP      : {len(b['l2_sep']):4d}")
        print(f"      └─ R_EXACT_REFUTED      : {len(b['exact_ref']):4d}")
        print(f"    ONE_WAY_IMPLICATION_ONLY  : {len(b['one_way_only']):4d} | All: {pct(len(b['one_way_only']), n_all):>6s} | OK: {pct(len(b['one_way_only']), n_ok):>6s} (total one-way={len(b['one_way_all'])})")
        print(f"    OPEN_NO_HARD_EVIDENCE     : {len(b['unk_open']):4d} | All: {pct(len(b['unk_open']), n_all):>6s} | OK: {pct(len(b['unk_open']), n_ok):>6s}")
        if b["vac_non_hn"] or b["vac_all"]:
            print(f"    VACUOUS_DOMAIN_ONLY       : {len(b['vac_non_hn']):4d} | All: {pct(len(b['vac_non_hn']), n_all):>6s} | OK: {pct(len(b['vac_non_hn']), n_ok):>6s} (total vacuous={len(b['vac_all'])})")
        if b["other"]:
            print(f"    VACUOUS_BOTH              : {len(b['other']):4d}")
        print(f"    Junk-Hazard Flags         : {len(b['hazards']):4d}")
        sub_ok = [r for r in sub if r.get("status") == "OK"]
        print("    Layer 1 Verdict breakdown (OK):", dict(Counter(r.get("verdict") for r in sub_ok)))
        print("    Layer 2 Contract breakdown (OK):", dict(Counter(r.get("contract_rel") for r in sub_ok if r.get("contract_rel") not in (None, "NONE"))))
        if not label_val and b["eq"]:
            print(f"    [!] EQUIVALENT on dataset_correct=False ({len(b['eq'])}):")
            for r in b["eq"]:
                print(f"        - {r.get('sample_id')} ({r.get('problem_id')}): method={r.get('method')}, cert={r.get('cert_kind')}")

    if args.beq_jsonl:
        beq_map = {}
        with open(args.beq_jsonl, "r", encoding="utf-8") as bf:
            for line in bf:
                t = line.strip()
                if t:
                    br = json.loads(t)
                    beq_map[br["sample_id"]] = br
        print_three_col_section(rows, beq_map)

    ref_flagged = [r for r in ok if is_ref_falsified(r)]
    if ok:
        print("-" * 88)
        print("  THREE-WAY SINGLE-SIDE / INEQUIVALENCE BREAKDOWN (OK pairs, Correct vs Incorrect):")
        def split_tf(pred_fn):
            t_cnt = sum(1 for r in ok if get_dataset_correct(r) is True and pred_fn(r))
            f_cnt = sum(1 for r in ok if get_dataset_correct(r) is False and pred_fn(r))
            return t_cnt, f_cnt, t_cnt + f_cnt
        ineq_t, ineq_f, ineq_all = split_tf(is_l1_proved_inequiv)
        fals1_t, fals1_f, fals1_all = split_tf(lambda r: r.get("verdict") in ("LEFT_FALSIFIED", "RIGHT_FALSIFIED"))
        fals2_t, fals2_f, fals2_all = split_tf(lambda r: r.get("verdict") == "BOTH_FALSIFIED")
        vac1_t, vac1_f, vac1_all = split_tf(
            lambda r: r.get("verdict") in ("VACUOUS_LEFT", "VACUOUS_RIGHT") and not is_l1_proved_inequiv(r)
        )
        print(f"    1. 一边为真一边为假（已证不等价） : total={ineq_all:4d} | dataset_correct=True: {ineq_t:4d} | dataset_correct=False: {ineq_f:4d}")
        print(f"    2. 仅一侧被证伪（另一侧未决）     : total={fals1_all:4d} | dataset_correct=True: {fals1_t:4d} | dataset_correct=False: {fals1_f:4d}  [另：两侧均证伪 BOTH_FALSIFIED: True={fals2_t}, False={fals2_f}]")
        print(f"    3. 仅一侧空真（未构成已证不等价） : total={vac1_all:4d} | dataset_correct=True: {vac1_t:4d} | dataset_correct=False: {vac1_f:4d}")
    if ref_flagged:
        print("-" * 88)
        print(f"  [!] REF Falsified Flags ({len(ref_flagged)} — possible reference formalization issues):")
        for r in ref_flagged[:25]:
            print(f"      - {r.get('sample_id')} ({r.get('problem_id')}): {r.get('verdict')} [correct={get_dataset_correct(r)}], wits={r.get('witnesses')}")
        if len(ref_flagged) > 25:
            print(f"      ... and {len(ref_flagged) - 25} more.")

    if ok:
        print("-" * 88)
        print("  INDEPENDENT PROVABILITY FLAG (`10-A` `any_side_proved`) SUMMARY (OK pairs):")
        flagged_ok = [r for r in ok if r.get("any_side_proved")]
        print(
            f"    Flagged any_side_proved   : {len(flagged_ok)} / {len(ok)} ({pct(len(flagged_ok), len(ok))}) "
            f"[s1_proved={sum(1 for r in ok if r.get('s1_proved'))}, s2_proved={sum(1 for r in ok if r.get('s2_proved'))}, "
            f"both={sum(1 for r in ok if r.get('s1_proved') and r.get('s2_proved'))}]"
        )
        for label_val, title in [(True, "dataset_correct = TRUE"), (False, "dataset_correct = FALSE")]:
            sub_f = [r for r in flagged_ok if get_dataset_correct(r) is label_val]
            sub_ok_n = sum(1 for r in ok if get_dataset_correct(r) is label_val)
            eq_def_iso = [r for r in sub_f if r.get("verdict") == "EQUIVALENT" and r.get("cert_kind") in STRICT_EXEMPT_EQUIV_CERTS]
            eq_non_iso = [r for r in sub_f if r.get("verdict") == "EQUIVALENT" and r.get("cert_kind") not in STRICT_EXEMPT_EQUIV_CERTS]
            non_eq_f = [r for r in sub_f if r.get("verdict") != "EQUIVALENT"]
            print(
                f"      {title:<22}: {len(sub_f)} / {sub_ok_n} ({pct(len(sub_f), sub_ok_n)}) "
                f"[EQUIV(def/iso)={len(eq_def_iso)}, EQUIV(non-def/non-iso)={len(eq_non_iso)}, non-EQUIV={len(non_eq_f)}]"
            )
            if sub_f:
                print(f"        verdict breakdown: {dict(Counter(r.get('verdict') for r in sub_f))}")

    res_rows = [r for r in ok if r.get("residual_status") is not None]
    null_res_rows = [r for r in ok if r.get("residual_status") is None]
    if ok:
        print("-" * 88)
        print("  RESIDUAL R REDUCTION SUMMARY (OK pairs):")
        status_cnt = Counter(r.get("residual_status") for r in ok)
        print(f"    Status counts (OK={len(ok)}) : {dict(status_cnt)} (null={len(null_res_rows)})")
        reduced = [r for r in res_rows if r.get("residual_status") == "REDUCED"]
        if reduced:
            suff_ok = [r for r in reduced if r.get("has_residual_suff_cert")]
            exact_rows = [r for r in reduced if r.get("residual_exactness") == "EXACT"]
            exact_ok = [r for r in exact_rows if r.get("has_residual_exact_cert")]
            comp_rows = [r for r in exact_rows if r.get("compact_lossy_stmt") is not None]
            comp_cert_ok = [r for r in comp_rows if r.get("has_compact_lossy_cert")]
            lossy_rows = [r for r in reduced if r.get("residual_exactness") == "LOSSY"]
            refuted_rows = [r for r in reduced if r.get("residual_refuted") and r.get("residual_refute_status") != "REFUTED_OFF_DOMAIN"]
            off_domain_refuted = [r for r in reduced if r.get("residual_refute_status") == "REFUTED_OFF_DOMAIN"]
            refute_cert_ok = [r for r in refuted_rows if r.get("has_residual_refute_cert")]
            ratios = [
                (r.get("residual_ast_nodes") / r.get("raw_ast_nodes"))
                for r in reduced
                if r.get("raw_ast_nodes") and r.get("residual_ast_nodes") is not None
            ]
            raw_sum = sum(r.get("raw_ast_nodes") or 0 for r in reduced)
            red_sum = sum(r.get("residual_ast_nodes") or 0 for r in reduced)
            agg_ratio = (red_sum / raw_sum) if raw_sum > 0 else 1.0
            agg_shrink = (1.0 - agg_ratio) * 100.0
            med_ratio = statistics.median(ratios) if ratios else 1.0
            mean_ratio = statistics.mean(ratios) if ratios else 1.0
            le50 = sum(1 for x in ratios if x <= 0.5)
            le70 = sum(1 for x in ratios if x <= 0.7)
            print(f"    Sufficiency Cert (REDUCED): {len(suff_ok)} / {len(reduced)} (target = 100%)")
            print(f"    EXACT Dual Cert (EXACT)   : {len(exact_ok)} / {len(exact_rows)} (with compactLossy companion={len(comp_rows)}, cert={len(comp_cert_ok)}/{len(comp_rows)})")
            print(f"    LOSSY Primary             : {len(lossy_rows)}")
            print(f"    EXACT Refuted (in-domain) : {len(refuted_rows)} / {len(exact_rows)} (cert={len(refute_cert_ok)}/{len(refuted_rows)}, off_domain={len(off_domain_refuted)})")
            for rr in refuted_rows[:20]:
                print(f"      [REFUTED-EXACT] {rr.get('sample_id')} ({rr.get('problem_id')}) [correct={get_dataset_correct(rr)}]: wit={rr.get('residual_refute_witness')}")
            if len(refuted_rows) > 20:
                print(f"      ... and {len(refuted_rows) - 20} more EXACT refutations.")
            for rr in off_domain_refuted[:20]:
                print(f"      [OFF-DOMAIN-REFUTED] {rr.get('sample_id')} ({rr.get('problem_id')}) [correct={get_dataset_correct(rr)}]: wit={rr.get('residual_refute_witness')}")
            print(f"    Targets (REDUCED)         : {dict(Counter(r.get('residual_target') for r in reduced))}")
            print(f"    AST Size Ratio (R / raw)  : median={med_ratio:.3f}, mean={mean_ratio:.3f}, <=0.50: {le50}/{len(reduced)}, <=0.70: {le70}/{len(reduced)}, total={red_sum}/{raw_sum} ({agg_ratio:.3f}x, -{agg_shrink:.1f}% nodes)")
            rule_cnt = Counter(op for r in reduced for op in (r.get("residual_ops") or []))
            if rule_cnt:
                print(f"    Rule frequency (primary)  : {dict(rule_cnt)}")
            if comp_rows:
                comp_cnt = Counter(op for r in comp_rows for op in (r.get("compact_lossy_ops") or []))
                print(f"    Rule frequency (compact)  : {dict(comp_cnt)}")
        open_res = [r for r in res_rows if r.get("verdict") in ({"UNKNOWN"} | ONE_WAY_VERDICTS)]
        for label_val, title in [(True, "dataset_correct = TRUE"), (False, "dataset_correct = FALSE")]:
            sub_open = [r for r in open_res if get_dataset_correct(r) is label_val]
            sub_red = [r for r in sub_open if r.get("residual_status") == "REDUCED"]
            if sub_open:
                print(f"    Open {title:<22}: REDUCED {len(sub_red)} / {len(sub_open)} ({pct(len(sub_red), len(sub_open))})")

    ds_rows = [r for r in ok if r.get("downstream_direct_solved") is not None]
    if ds_rows:
        print("-" * 88)
        print("  BUILT-IN KERNEL-LIFTED TACTIC PROVER (`--eval-downstream`, Lean v4.36.0) ON OPEN OK PAIRS:")
        for label_val, title in [(True, "dataset_correct = TRUE"), (False, "dataset_correct = FALSE")]:
            sub = [r for r in ds_rows if get_dataset_correct(r) is label_val]
            if not sub:
                continue
            ctrl = [r for r in sub if r.get("downstream_direct_solved")]
            treat = [r for r in sub if r.get("downstream_residual_solved")]
            union = [r for r in sub if r.get("downstream_direct_solved") or r.get("downstream_residual_solved")]
            wins = [r for r in sub if r.get("downstream_residual_solved") and not r.get("downstream_direct_solved")]
            print(f"    {title} (Open OK={len(sub)}): Control(raw)={len(ctrl)}, Treatment(R)={len(treat)}, Union={len(union)}, NetNewWins={len(wins)}")
            for r in wins[:10]:
                print(f"      [WIN!] {r.get('sample_id')} ({r.get('problem_id')}): R_tac={r.get('downstream_residual_tactic')}, exact={r.get('residual_exactness')}, target={r.get('residual_target')}")
            if len(wins) > 10:
                print(f"      ... and {len(wins) - 10} more.")
    print("=" * 88)


if __name__ == "__main__":
    main()
