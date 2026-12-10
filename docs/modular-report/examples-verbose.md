# Modular report examples · verbose

A and B follow the input order. The same records appear in all three galleries. Two residual cases use [kernel-checked Lean fixtures](../../tests/fixtures/ResidualReportExamples.lean). Frozen-v2 search emits neither of these residual outcomes. Historical process failures are identified individually.

[Default](examples.md) · [Compact](examples-compact.md) · [Verbose](examples-verbose.md)

## 1. Direct equivalence

Validation suite `valid6`, record `valid_0354`.

~~~~text
Verdict: A ↔ B proved ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "definitional_iff",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (X : Type u_1) [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] (G : ℕ → Set X),\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n) ↔\n  ∀ {X : Type u_1} [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℕ → Set X},\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n"
  },
  "method": "definitional-equivalence",
  "verdict": "EQUIVALENT"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓
  Recorded details:
```json
{
  "a_implies_b": "PROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "iff_mp",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (X : Type u_1) [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] (G : ℕ → Set X),\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n) →\n  ∀ {X : Type u_1} [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℕ → Set X},\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n"
  },
  "a_implies_b_proved_directly": true,
  "advisory_warning": null,
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "iff_mpr",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℕ → Set X},\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n) →\n  ∀ (X : Type u_1) [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] (G : ℕ → Set X),\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "definitional_iff",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (X : Type u_1) [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] (G : ℕ → Set X),\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n) ↔\n  ∀ {X : Type u_1} [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℕ → Set X},\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n"
  },
  "equiv_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "definitional_iff",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (X : Type u_1) [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] (G : ℕ → Set X),\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n) ↔\n  ∀ {X : Type u_1} [inst : MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℕ → Set X},\n    (∀ (n : ℕ), IsOpen (G n) ∧ Dense (G n)) → ∃ x, ∀ (n : ℕ), x ∈ G n"
  },
  "equiv_cert_kind": "definitional_iff",
  "equiv_proved_directly": true,
  "equivalence_tier": "DEFINITIONAL",
  "has_a_implies_b_cert": true,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": true,
  "status": "EQUIVALENT"
}
```

Difference
  No separate premise or conclusion comparison was recorded.
  Recorded details:
```json
{
  "alignment_note": "definitional (raw)",
  "alignments_checked": 0,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not applicable: equivalence is already established.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 209,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": 1,
  "residual_stmt": "True",
  "status": "TRIVIAL_TRUE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 2. B is false

Validation suite `valid6`, record `valid_0909`.

~~~~text
Verdict: B is false ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ (n : ℕ), Filter.Tendsto (fun i => √(↑n + 1) - √↑n) Filter.atTop (𝓝 0)"
  },
  "method": "right-falsified",
  "verdict": "RIGHT_FALSIFIED"
}
```

Each statement
  A  undecided (none found within budget)
  B  false — counterexample: `n := 0` ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [
      {
        "type": "ℕ",
        "value": "0",
        "var": "n"
      }
    ],
    "cert_kind": "proved_false",
    "cert_theorem": "¬∀ (n : ℕ), Filter.Tendsto (fun i => √(↑n + 1) - √↑n) Filter.atTop (𝓝 0)",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_false",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "¬∀ (n : ℕ), Filter.Tendsto (fun i => √(↑n + 1) - √↑n) Filter.atTop (𝓝 0)"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "REFUTED_FALSE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": "n := 0"
  }
}
```

Relation
  A → B open.
  B → A holds trivially because B is false.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED_TRIVIALLY",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ (n : ℕ), Filter.Tendsto (fun i => √(↑n + 1) - √↑n) Filter.atTop (𝓝 0)"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "RIGHT_FALSIFIED"
}
```

Difference
  Premises: no difference found.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (n) ↔ (n) [1/1 alignments unrefuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "UNPROVED",
    "a_conclusion_implies_b_unconditional": "UNPROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (n) ↔ (n)",
    "assumptions_relation_v1": "SAME",
    "b_assumptions_imply_a": "PROVED",
    "b_conclusion_implies_a_on_shared": "UNPROVED",
    "b_conclusion_implies_a_unconditional": "UNPROVED",
    "conclusion_on_shared_domain": "unknown",
    "conclusion_unconditional": "unknown",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "UNKNOWN",
    "conclusions_relation_unconditional_v1": "UNKNOWN",
    "disjoint_on_shared_domain": false,
    "domain_relation": "equivalent",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "ℕ",
        "var_a": "n",
        "var_b": "n"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "UNPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (n) ↔ (n)",
        "assumptions_relation_v1": "SAME",
        "b_assumptions_imply_a": "PROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "UNKNOWN",
        "disjoint_on_shared_domain": false,
        "domain_relation": "equivalent",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "aligned (n) ↔ (n)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  Not applicable: no residual was required.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 193,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "NOT_APPLICABLE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 3. Both true with different premises

Native CLI. A is `∀ n : ℕ, n > 0 → n + 1 > 0`. B is `∀ n : ℕ, n + 1 > 0`.

~~~~text
Verdict: A and B are both true ✓. Their premises differ ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_true",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ n > 0, n + 1 > 0) ∧ ∀ (n : ℕ), n + 1 > 0"
  },
  "method": "both-proved-true",
  "verdict": "BOTH_TRUE"
}
```

Each statement
  A  true ✓
  B  true ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": "proved_true",
    "cert_theorem": "∀ n > 0, n + 1 > 0",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_true",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "∀ n > 0, n + 1 > 0"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "PROVED_TRUE",
    "tactic": "norm_num",
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": "proved_true",
    "cert_theorem": "∀ (n : ℕ), n + 1 > 0",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_true",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "∀ (n : ℕ), n + 1 > 0"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "PROVED_TRUE",
    "tactic": "norm_num",
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A ↔ B holds trivially because both are true.
  B → A proved ✓
  No direct proof of A ↔ B was found.
  Caution: Both statements are true. An example shows a difference for every way of matching their variables.
  Recorded details:
```json
{
  "a_implies_b": "PROVED_TRIVIALLY",
  "a_implies_b_by_truth": true,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": "Both statements hold. The structural layer records a witness for each admissible correspondence.",
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": {
    "axioms": [
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_aligned_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), n + 1 > 0) → ∀ n > 0, n + 1 > 0"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_true",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ n > 0, n + 1 > 0) ∧ ∀ (n : ℕ), n + 1 > 0"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "TRIVIALLY_EQUIVALENT_BOTH_TRUE"
}
```

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (n) ↔ (n) [all 1/1 alignments refuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": true,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (n) ↔ (n)",
    "assumptions_relation_v1": "B_BROADER",
    "b_assumptions_imply_a": "DISPROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "right_broader",
    "domain_witness": "n := 0",
    "separation_witnesses": [
      {
        "assignment": [
          {
            "type": "ℕ",
            "value": "0",
            "var": "n"
          }
        ],
        "certificate": {
          "axioms": [],
          "cert_kind": "domain_witness",
          "kernel_verified": true,
          "level_params": [],
          "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
          "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
        },
        "fails_in": "A",
        "holds_in": "B",
        "label": "n := 0",
        "target": "ASSUMPTIONS"
      }
    ],
    "variable_map": [
      {
        "type": "ℕ",
        "var_a": "n",
        "var_b": "n"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (n) ↔ (n)",
        "assumptions_relation_v1": "B_BROADER",
        "b_assumptions_imply_a": "DISPROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "right_broader",
        "domain_witness": "n := 0",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "n := 0",
            "target": "ASSUMPTIONS"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "aligned (n) ↔ (n)",
      "refutation_cert": {
        "axioms": [],
        "cert_kind": "domain_witness",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
      },
      "relation": "RIGHT_BROADER_DOMAIN",
      "relation_cert": {
        "axioms": [
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "domain_subsumes",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "(∀ (n : ℕ), 0 < n → True) ∧ (¬∀ (n : ℕ), True → 0 < n) ∧ ∀ (n : ℕ), 0 < n ∧ True → 0 < n + 1 → 0 < n + 1"
      }
    }
  ]
}
```

Residual
  R: `∀ (n : ℕ), 0 < n ↔ True`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0`, so the aligned premises and conclusions differ ✓
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": "theorem res_lhs : ∀ (n : ℕ), 0 < n := sorry",
  "beq_rhs_stmt": "theorem res_rhs : ∀ (n : ℕ), True := sorry",
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": {
    "axioms": [],
    "cert_kind": "residual_refuted_exact_target",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬((∀ (n : ℕ), 0 < n ↔ True) ∧ ∀ (n : ℕ), 0 < n + 1 ↔ 0 < n + 1)"
  },
  "exact_target_cert": {
    "axioms": [],
    "cert_kind": "residual_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n ↔ True) ↔ (∀ (n : ℕ), 0 < n ↔ True) ∧ ∀ (n : ℕ), 0 < n + 1 ↔ 0 < n + 1"
  },
  "exactness": "EXACT",
  "ops_applied": [
    "R_FORALL_CONGR",
    "R_CANCEL_EQUIV_COMPONENT",
    "R_UNIT_NORM"
  ],
  "raw_ast_nodes": 107,
  "refute_assignments": [
    {
      "type": "ℕ",
      "value": "0",
      "var": "n"
    }
  ],
  "refute_status": "REFUTED_IN_DOMAIN",
  "refute_witness": "n := 0",
  "refuted": true,
  "residual_ast_nodes": 23,
  "residual_stmt": "∀ (n : ℕ), 0 < n ↔ True",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [],
    "cert_kind": "residual_suff_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n ↔ True) → ((∀ n > 0, n + 1 > 0) ↔ ∀ (n : ℕ), n + 1 > 0)"
  },
  "target_kind": "CONTRACT"
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 4. One direction with a separation witness

Validation suite `valid6`, record `valid_0440`.

~~~~text
Verdict: A → B proved ✓, B → A open. Their premises differ (all 2 ways of matching the variables) ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_aligned_imp",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {G : Type u_1} [inst : Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)) →\n  ∀ {G : Type u_1} [inst : Group G] {x g : G}, x * g = g * x → orderOf x = orderOf (g⁻¹ * x * g)"
  },
  "method": "domain-subsumption",
  "verdict": "IMPLIES_LEFT_ONLY"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B proved ✓
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "PROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_aligned_imp",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {G : Type u_1} [inst : Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)) →\n  ∀ {G : Type u_1} [inst : Group G] {x g : G}, x * g = g * x → orderOf x = orderOf (g⁻¹ * x * g)"
  },
  "a_implies_b_proved_directly": true,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_aligned_imp",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {G : Type u_1} [inst : Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)) →\n  ∀ {G : Type u_1} [inst : Group G] {x g : G}, x * g = g * x → orderOf x = orderOf (g⁻¹ * x * g)"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": true,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "A_IMPLIES_B_REVERSE_OPEN"
}
```

Difference
  Premises differ: A covers cases that B excludes (all 2 ways of matching the variables) ✓
    Witness: `G := Equiv.Perm (Fin 3)`, `x := Equiv.swap (0 : Fin 3) 1`, `g := Equiv.swap (1 : Fin 3) 2` satisfies A's premises but not B's.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (G, x, g) ↔ (G, x, g) [all 2/2 alignments refuted]",
  "alignments_checked": 2,
  "all_alignments_complete": true,
  "all_alignments_refuted": true,
  "component_diff": {
    "a_assumptions_imply_b": "DISPROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (G, x, g) ↔ (G, x, g)",
    "assumptions_relation_v1": "A_BROADER",
    "b_assumptions_imply_a": "PROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "left_broader",
    "domain_witness": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
    "separation_witnesses": [
      {
        "assignment": [
          {
            "type": "Type",
            "value": "Equiv.Perm (Fin 3)",
            "var": "G"
          },
          {
            "type": "Equiv.Perm (Fin 3)",
            "value": "Equiv.swap (0 : Fin 3) 1",
            "var": "x"
          },
          {
            "type": "Equiv.Perm (Fin 3)",
            "value": "Equiv.swap (1 : Fin 3) 2",
            "var": "g"
          }
        ],
        "certificate": {
          "axioms": [
            "Classical.choice",
            "Quot.sound",
            "propext"
          ],
          "cert_kind": "domain_witness",
          "kernel_verified": true,
          "level_params": [],
          "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
          "theorem_type": "¬∀ {G : Type} [inst : Group G] (x g : G), True → x * g = g * x"
        },
        "fails_in": "B",
        "holds_in": "A",
        "label": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
        "target": "ASSUMPTIONS"
      }
    ],
    "variable_map": [
      {
        "type": "Type u_1",
        "var_a": "G",
        "var_b": "G"
      },
      {
        "type": "G✝",
        "var_a": "x",
        "var_b": "x"
      },
      {
        "type": "G✝",
        "var_a": "g",
        "var_b": "g"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "DISPROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (G, x, g) ↔ (G, x, g)",
        "assumptions_relation_v1": "A_BROADER",
        "b_assumptions_imply_a": "PROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "left_broader",
        "domain_witness": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "Type",
                "value": "Equiv.Perm (Fin 3)",
                "var": "G"
              },
              {
                "type": "Equiv.Perm (Fin 3)",
                "value": "Equiv.swap (0 : Fin 3) 1",
                "var": "x"
              },
              {
                "type": "Equiv.Perm (Fin 3)",
                "value": "Equiv.swap (1 : Fin 3) 2",
                "var": "g"
              }
            ],
            "certificate": {
              "axioms": [
                "Classical.choice",
                "Quot.sound",
                "propext"
              ],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {G : Type} [inst : Group G] (x g : G), True → x * g = g * x"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
            "target": "ASSUMPTIONS"
          }
        ],
        "variable_map": [
          {
            "type": "Type u_1",
            "var_a": "G",
            "var_b": "G"
          },
          {
            "type": "G✝",
            "var_a": "x",
            "var_b": "x"
          },
          {
            "type": "G✝",
            "var_a": "g",
            "var_b": "g"
          }
        ]
      },
      "mapping": "aligned (G, x, g) ↔ (G, x, g)",
      "refutation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "domain_witness",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ {G : Type} [inst : Group G] (x g : G), True → x * g = g * x"
      },
      "relation": "LEFT_BROADER_DOMAIN",
      "relation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "domain_subsumes",
        "kernel_verified": true,
        "level_params": [
          "u_1"
        ],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "(∀ {G : Type u_1} [inst : Group G] (x g : G), x * g = g * x → True) ∧\n  (¬∀ {G : Type} [inst : Group G] (x g : G), True → x * g = g * x) ∧\n    ∀ {G : Type u_1} [inst : Group G] (x g : G),\n      True ∧ x * g = g * x → orderOf x = orderOf (g⁻¹ * x * g) → orderOf x = orderOf (g⁻¹ * x * g)"
      }
    },
    {
      "components": {
        "a_assumptions_imply_b": "DISPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "UNPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (G, g, x) ↔ (G, x, g)",
        "assumptions_relation_v1": "A_BROADER",
        "b_assumptions_imply_a": "PROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "UNKNOWN",
        "disjoint_on_shared_domain": false,
        "domain_relation": "left_broader",
        "domain_witness": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "Type",
                "value": "Equiv.Perm (Fin 3)",
                "var": "G"
              },
              {
                "type": "Equiv.Perm (Fin 3)",
                "value": "Equiv.swap (0 : Fin 3) 1",
                "var": "x"
              },
              {
                "type": "Equiv.Perm (Fin 3)",
                "value": "Equiv.swap (1 : Fin 3) 2",
                "var": "g"
              }
            ],
            "certificate": {
              "axioms": [
                "Classical.choice",
                "Quot.sound",
                "propext"
              ],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {G : Type} [inst : Group G] (x g : G), True → g * x = x * g"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "G := Equiv.Perm (Fin 3), x := Equiv.swap (0 : Fin 3) 1, g := Equiv.swap (1 : Fin 3) 2",
            "target": "ASSUMPTIONS"
          }
        ],
        "variable_map": [
          {
            "type": "Type u_1",
            "var_a": "G",
            "var_b": "G"
          },
          {
            "type": "G✝",
            "var_a": "g",
            "var_b": "x"
          },
          {
            "type": "G✝",
            "var_a": "x",
            "var_b": "g"
          }
        ]
      },
      "mapping": "permuted (G, g, x) ↔ (G, x, g)",
      "refutation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "refuted_alignment_component",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ {G : Type} [inst : Group G] (x g : G), True → g * x = x * g"
      },
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  No smaller certified residual was found.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 361,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "UNREDUCED",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 5. One direction with an open converse

Validation suite `valid6`, record `valid_0117`.

~~~~text
Verdict: A → B proved ✓, B → A open. A and B could not be aligned
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_relevant_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "IsAlgebraic ℚ (Real.cos (π / 180)) → ∀ (n : ℕ), IsAlgebraic ℚ (Real.cos (1 / 180 * π))"
  },
  "method": "one-way-relevant-implication",
  "verdict": "IMPLIES_LEFT_ONLY"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B proved ✓
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "PROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_relevant_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "IsAlgebraic ℚ (Real.cos (π / 180)) → ∀ (n : ℕ), IsAlgebraic ℚ (Real.cos (1 / 180 * π))"
  },
  "a_implies_b_proved_directly": true,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_relevant_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "IsAlgebraic ℚ (Real.cos (π / 180)) → ∀ (n : ℕ), IsAlgebraic ℚ (Real.cos (1 / 180 * π))"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": true,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "A_IMPLIES_B_REVERSE_OPEN"
}
```

Difference
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_note": "unaligned (incompatible binder signature)",
  "alignments_checked": 0,
  "all_alignments_complete": false,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_complete": false,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 233,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "UNREDUCED",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not aligned: different numbers of variables (A: 0, B: 1). All matchings were checked.
  Variables
    A: none
    B: `n : ℕ`
  Instances
    A: none
    B: none
  Premises
    A: none
    B: none
  Conclusion
    A: `IsAlgebraic ℚ (Real.cos (π / 180))`
    B: `IsAlgebraic ℚ (Real.cos (1 / 180 * π))`
  Recorded details:
```json
{
  "enumeration_exhausted": true,
  "left": {
    "conclusion": "IsAlgebraic ℚ (Real.cos (π / 180))",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [],
    "premises": [],
    "variables": []
  },
  "reason": "object_variable_count_mismatch",
  "right": {
    "conclusion": "IsAlgebraic ℚ (Real.cos (1 / 180 * π))",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [],
    "premises": [],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "n",
        "type": "ℕ"
      }
    ]
  }
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 6. Unaligned, both false

Validation suite `valid6`, record `valid_0517`.

~~~~text
Verdict: A and B are both false ✓. A and B could not be aligned
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_false",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(¬∀ {p : ℕ} {hp : Nat.Prime p}, (∃ r, p = 2 ^ r + 1) → ∃ k, p = 2 ^ 2 ^ k + 1) ∧\n  ¬∀ {r k p : ℕ}, Nat.Prime p → p = 2 ^ r + 1 → p = 2 ^ 2 ^ k + 1"
  },
  "method": "both-refuted",
  "verdict": "BOTH_FALSIFIED"
}
```

Each statement
  A  false — counterexample: `p := 2`, `x := 0` ✓
  B  false — counterexample: `r := 0`, `k := 0`, `p := 2` ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [
      {
        "type": "ℕ",
        "value": "2",
        "var": "p"
      },
      {
        "type": "ℕ",
        "value": "0",
        "var": "x"
      }
    ],
    "cert_kind": "proved_false",
    "cert_theorem": "¬∀ {p : ℕ} {hp : Nat.Prime p}, (∃ r, p = 2 ^ r + 1) → ∃ k, p = 2 ^ 2 ^ k + 1",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_false",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "¬∀ {p : ℕ} {hp : Nat.Prime p}, (∃ r, p = 2 ^ r + 1) → ∃ k, p = 2 ^ 2 ^ k + 1"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "REFUTED_FALSE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": "p := 2, x := 0"
  },
  "right": {
    "assignments": [
      {
        "type": "ℕ",
        "value": "0",
        "var": "r"
      },
      {
        "type": "ℕ",
        "value": "0",
        "var": "k"
      },
      {
        "type": "ℕ",
        "value": "2",
        "var": "p"
      }
    ],
    "cert_kind": "proved_false",
    "cert_theorem": "¬∀ {r k p : ℕ}, Nat.Prime p → p = 2 ^ r + 1 → p = 2 ^ 2 ^ k + 1",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_false",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "¬∀ {r k p : ℕ}, Nat.Prime p → p = 2 ^ r + 1 → p = 2 ^ 2 ^ k + 1"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "REFUTED_FALSE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": "r := 0, k := 0, p := 2"
  }
}
```

Relation
  A ↔ B holds trivially because both are false.
  B → A proved ✓
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "PROVED_TRIVIALLY",
  "a_implies_b_by_truth": true,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "skeleton_fol_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {r k p : ℕ}, Nat.Prime p → p = 2 ^ r + 1 → p = 2 ^ 2 ^ k + 1) →\n  ∀ {p : ℕ} {hp : Nat.Prime p}, (∃ r, p = 2 ^ r + 1) → ∃ k, p = 2 ^ 2 ^ k + 1"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_false",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(¬∀ {p : ℕ} {hp : Nat.Prime p}, (∃ r, p = 2 ^ r + 1) → ∃ k, p = 2 ^ 2 ^ k + 1) ∧\n  ¬∀ {r k p : ℕ}, Nat.Prime p → p = 2 ^ r + 1 → p = 2 ^ 2 ^ k + 1"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "TRIVIALLY_EQUIVALENT_BOTH_FALSE"
}
```

Difference
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_note": "unaligned (incompatible binder signature)",
  "alignments_checked": 0,
  "all_alignments_complete": false,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 361,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "NOT_APPLICABLE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not aligned: different numbers of variables (A: 2, B: 3). All matchings were checked.
  Variables
    A: `p : ℕ`, `x : ℕ`
    B: `r : ℕ`, `k : ℕ`, `p : ℕ`
  Instances
    A: none
    B: none
  Premises
    A: `hp : Nat.Prime p`, `hx : p = 2 ^ x + 1`
    B: `h : Nat.Prime p`, `p1 : p = 2 ^ r + 1`
  Conclusion
    A: `∃ k, p = 2 ^ 2 ^ k + 1`
    B: `p = 2 ^ 2 ^ k + 1`
  Recorded details:
```json
{
  "enumeration_exhausted": true,
  "left": {
    "conclusion": "∃ k, p = 2 ^ 2 ^ k + 1",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "hp",
        "type": "Nat.Prime p"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "hx",
        "type": "p = 2 ^ x + 1"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "p",
        "type": "ℕ"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "x",
        "type": "ℕ"
      }
    ]
  },
  "reason": "object_variable_count_mismatch",
  "right": {
    "conclusion": "p = 2 ^ 2 ^ k + 1",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "h",
        "type": "Nat.Prime p"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "p1",
        "type": "p = 2 ^ r + 1"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "r",
        "type": "ℕ"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "k",
        "type": "ℕ"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "p",
        "type": "ℕ"
      }
    ]
  }
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 7. Vacuity

Validation suite `valid6`, record `valid_1345`.

~~~~text
Verdict: B is vacuously true ✓. Matching was not attempted
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "vacuous_domain",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "((∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n → Fintype.card G < n - 1 → ∃ g, g ≠ 1) ↔\n    ∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n ∧ Fintype.card G < n - 1 → ∃ g, g ≠ 1) ∧\n  ∀ (G : Type u_1) [Group G] [inst : Fintype G] {n : ℕ}, ¬(Fintype.card G = n ∧ Fintype.card G < n - 1)"
  },
  "method": "vacuity-checker",
  "verdict": "VACUOUS_RIGHT"
}
```

Each statement
  A  undecided (none found within budget)
  B  vacuously true (its premises cannot hold together) ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": "vacuous_true",
    "cert_theorem": "∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ}, Fintype.card G = n → Fintype.card G < n - 1 → ∃ g, g ≠ 1",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "vacuous_true",
      "kernel_verified": true,
      "level_params": [
        "u_1"
      ],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ}, Fintype.card G = n → Fintype.card G < n - 1 → ∃ g, g ≠ 1"
    },
    "has_cert": true,
    "is_vacuous": true,
    "normalization_fallback": false,
    "source": "vacuity",
    "status": "VACUOUS_TRUE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "vacuous_assumptions",
      "kernel_verified": true,
      "level_params": [
        "u_1"
      ],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "((∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n → Fintype.card G < n - 1 → ∃ g, g ≠ 1) ↔\n    ∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n ∧ Fintype.card G < n - 1 → ∃ g, g ≠ 1) ∧\n  ∀ (G : Type u_1) [Group G] [inst : Fintype G] {n : ℕ}, ¬(Fintype.card G = n ∧ Fintype.card G < n - 1)"
    },
    "witness": null
  }
}
```

Relation
  A → B holds trivially because B is true.
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "PROVED_TRIVIALLY",
  "a_implies_b_by_truth": true,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "vacuous_domain",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "((∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n → Fintype.card G < n - 1 → ∃ g, g ≠ 1) ↔\n    ∀ (G : Type u_1) [inst : Group G] [inst_1 : Fintype G] {n : ℕ},\n      Fintype.card G = n ∧ Fintype.card G < n - 1 → ∃ g, g ≠ 1) ∧\n  ∀ (G : Type u_1) [Group G] [inst : Fintype G] {n : ℕ}, ¬(Fintype.card G = n ∧ Fintype.card G < n - 1)"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "VACUOUS_RIGHT"
}
```

Difference
  Not checked: matching was not attempted.
  Recorded details:
```json
{
  "alignment_note": "vacuous-domain",
  "alignments_checked": 0,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not checked: matching was not attempted.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 253,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "NOT_APPLICABLE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not aligned: whole-statement analysis returned before matching was attempted.
  Variables
    A: `G : Type u_1`, `H : Subgroup G`
    B: `G : Type u_1`, `n : ℕ`
  Instances
    A: `inst✝² : Group G`, `inst✝¹ : Fintype G`, `inst✝ : Fintype ↥H`
    B: `inst✝¹ : Group G`, `inst✝ : Fintype G`
  Premises
    A: `hG : 2 < Fintype.card G`
    B: `hG : Fintype.card G = n`, `h : Fintype.card G < n - 1`
  Conclusion
    A: `Fintype.card ↥H ≠ Fintype.card G - 1`
    B: `∃ g, g ≠ 1`
  Recorded details:
```json
{
  "enumeration_exhausted": null,
  "left": {
    "conclusion": "Fintype.card ↥H ≠ Fintype.card G - 1",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝²",
        "type": "Group G"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝¹",
        "type": "Fintype G"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝",
        "type": "Fintype ↥H"
      }
    ],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "hG",
        "type": "2 < Fintype.card G"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "G",
        "type": "Type u_1"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "H",
        "type": "Subgroup G"
      }
    ]
  },
  "reason": "alignment_not_attempted",
  "right": {
    "conclusion": "∃ g, g ≠ 1",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝¹",
        "type": "Group G"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝",
        "type": "Fintype G"
      }
    ],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "hG",
        "type": "Fintype.card G = n"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "h",
        "type": "Fintype.card G < n - 1"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "G",
        "type": "Type u_1"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "n",
        "type": "ℕ"
      }
    ]
  }
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 8. Truth derived from an implication (Munkres 23.2)

Validation suite `valid6`, record `valid_2105`.

~~~~text
Verdict: A and B are both true ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_true",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)) ∧\n  ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n)"
  },
  "method": "both-proved-true",
  "verdict": "BOTH_TRUE"
}
```

Each statement
  A  true (derived from an implication) ✓
  B  true ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": "true_from_implication",
    "cert_theorem": "∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "true_from_implication",
      "kernel_verified": true,
      "level_params": [
        "u_1"
      ],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "derived_from_implication",
    "status": "PROVED_TRUE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": "proved_true",
    "cert_theorem": "∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n)",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_true",
      "kernel_verified": true,
      "level_params": [
        "u_1"
      ],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n)"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "PROVED_TRUE",
    "tactic": "env_exact_search",
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A ↔ B holds trivially because both are true.
  B → A proved ✓
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "PROVED_TRIVIALLY",
  "a_implies_b_by_truth": true,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_relevant_imp",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n)) →\n  ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "trivially_equivalent_both_true",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)) ∧\n  ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n)"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "TRIVIALLY_EQUIVALENT_BOTH_TRUE"
}
```

Difference
  Premises: no difference found.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (X, A) ↔ (X, A) [1/1 alignments unrefuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (X, A) ↔ (X, A)",
    "assumptions_relation_v1": "UNKNOWN",
    "b_assumptions_imply_a": "UNPROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "unknown",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "Type u_1",
        "var_a": "X",
        "var_b": "X"
      },
      {
        "type": "ℕ → Set X✝",
        "var_a": "A",
        "var_b": "A"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (X, A) ↔ (X, A)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "Type u_1",
            "var_a": "X",
            "var_b": "X"
          },
          {
            "type": "ℕ → Set X✝",
            "var_a": "A",
            "var_b": "A"
          }
        ]
      },
      "mapping": "aligned (X, A) ↔ (X, A)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  R: `∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X}, (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is open.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": "theorem res_lhs : ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → ∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅ := sorry",
  "beq_rhs_stmt": "theorem res_rhs : ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1) := sorry",
  "compact_lossy_ast_nodes": 139,
  "compact_lossy_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "residual_suff_lossy_direct",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} {A : ℕ → Set X}, (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) →\n  ((∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n      (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)) ↔\n    ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n      (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n))"
  },
  "compact_lossy_ops": [
    "R_CANCEL_SHARED_CONJUNCT",
    "R_CANCEL_EQUIV_COMPONENT",
    "R_PEEL_IMP_CONGR",
    "R_UNIT_NORM",
    "R_PEEL_FORALL"
  ],
  "compact_lossy_stmt": "∀ {X : Type u_1} {A : ℕ → Set X}, (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)",
  "exact_refute_cert": null,
  "exact_target_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "residual_exact_contract",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))) ↔\n  (∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n      ((∀ (n : ℕ), IsConnected (A n)) ∧ ∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔\n        (∀ (n : ℕ), IsConnected (A n)) ∧ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) ∧\n    ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X}, IsConnected (⋃ n, A n) ↔ IsConnected (⋃ n, A n)"
  },
  "exactness": "EXACT",
  "ops_applied": [
    "R_CANCEL_SHARED_CONJUNCT",
    "R_FORALL_CONGR",
    "R_CANCEL_EQUIV_COMPONENT",
    "R_UNIT_NORM"
  ],
  "raw_ast_nodes": 215,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": 155,
  "residual_stmt": "∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n  (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "residual_suff_exact_contract",
    "kernel_verified": true,
    "level_params": [
      "u_1"
    ],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n    (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))) →\n  ((∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n      (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) → IsConnected (⋃ n, A n)) ↔\n    ∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X},\n      (∀ (n : ℕ), IsConnected (A n)) → (∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1)) → IsConnected (⋃ n, A n))"
  },
  "target_kind": "CONTRACT"
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 9. Exact component residual, refuted within the domain

Validation suite `B`, record `orig_vs_ver_147`.

~~~~text
Verdict: Undecided as whole statements. The aligned premises and conclusions differ ✓
Recorded details:
```json
{
  "certificate": null,
  "method": "exhausted",
  "verdict": "UNKNOWN"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": null,
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": false,
  "has_equiv_cert": false,
  "status": "NEITHER_PROVED"
}
```

Difference
  A difference is certified (see Residual) but was not localized to premises or conclusions. ✓
  Recorded details:
```json
{
  "alignment_note": "aligned (z) ↔ (z) [1/1 alignments unrefuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "UNPROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (z) ↔ (z)",
    "assumptions_relation_v1": "UNKNOWN",
    "b_assumptions_imply_a": "UNPROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "unknown",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "Fin 4 → ℂ",
        "var_a": "z",
        "var_b": "z"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (z) ↔ (z)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "Fin 4 → ℂ",
            "var_a": "z",
            "var_b": "z"
          }
        ]
      },
      "mapping": "aligned (z) ↔ (z)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": "theorem res_lhs : ∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ∀ (n : Fin 4), ‖z n‖ < 1 := sorry",
  "beq_rhs_stmt": "theorem res_rhs : ∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ∀ (n : Fin 4), ‖z n‖ = 1 := sorry",
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "residual_refuted_exact_target",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬((∀ (z : Fin 4 → ℂ),\n      ((∀ (n : Fin 4), ‖z n‖ < 1) ∧ ∀ (n : Fin 4), z n ≠ 1) ↔ (∀ (n : Fin 4), ‖z n‖ = 1) ∧ ∀ (n : Fin 4), z n ≠ 1) ∧\n    ∀ (z : Fin 4 → ℂ),\n      3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0 ↔ 3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0)"
  },
  "exact_target_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "residual_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)) ↔\n  (∀ (z : Fin 4 → ℂ),\n      ((∀ (n : Fin 4), ‖z n‖ < 1) ∧ ∀ (n : Fin 4), z n ≠ 1) ↔ (∀ (n : Fin 4), ‖z n‖ = 1) ∧ ∀ (n : Fin 4), z n ≠ 1) ∧\n    ∀ (z : Fin 4 → ℂ),\n      3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0 ↔ 3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0"
  },
  "exactness": "EXACT",
  "ops_applied": [
    "R_CANCEL_SHARED_CONJUNCT",
    "R_FORALL_CONGR",
    "R_CANCEL_EQUIV_COMPONENT",
    "R_UNIT_NORM"
  ],
  "raw_ast_nodes": 1207,
  "refute_assignments": [
    {
      "type": "Fin 4 → ℂ",
      "value": "0",
      "var": "z"
    }
  ],
  "refute_status": "REFUTED_IN_DOMAIN",
  "refute_witness": "z := 0 [pass2: z=fallback_zero]",
  "refuted": true,
  "residual_ast_nodes": 125,
  "residual_stmt": "∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "residual_suff_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)) →\n  ((∀ (z : Fin 4 → ℂ),\n      (∀ (n : Fin 4), ‖z n‖ < 1) → (∀ (n : Fin 4), z n ≠ 1) → 3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0) ↔\n    ∀ (z : Fin 4 → ℂ),\n      (∀ (n : Fin 4), ‖z n‖ = 1) → (∀ (n : Fin 4), z n ≠ 1) → 3 - z 0 - z 1 - z 2 - z 3 + z 0 * z 1 * z 2 * z 3 ≠ 0)"
  },
  "target_kind": "CONTRACT"
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 10. Exact whole-statement residual

Standalone kernel-checked presentation fixture. A is `True` and B is `False`. The fixture supplies a proof of the exact bridge and a refutation of its target. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  A and B are equivalent exactly when R holds ✓
  R is false at `n := 0`, so A and B are not equivalent ✓
  Recorded details:
```json
{
  "alignment_complete": false,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": {
    "axioms": [],
    "cert_kind": "residual_refuted_exact_target",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬(True ↔ False)"
  },
  "exact_target_cert": {
    "axioms": [],
    "cert_kind": "residual_exact_closed_iff",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), n ≠ 0) ↔ (True ↔ False)"
  },
  "exactness": "EXACT",
  "ops_applied": [],
  "raw_ast_nodes": 0,
  "refute_assignments": [
    {
      "type": "Nat",
      "value": "0",
      "var": "n"
    }
  ],
  "refute_status": "REFUTED_IN_DOMAIN",
  "refute_witness": null,
  "refuted": true,
  "residual_ast_nodes": null,
  "residual_stmt": "∀ (n : ℕ), n ≠ 0",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [],
    "cert_kind": "residual_suff_closed_iff",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), n ≠ 0) → (True ↔ False)"
  },
  "target_kind": "CLOSED_IFF"
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 11. Refuted sufficient residual with equal whole statements

Standalone kernel-checked presentation fixture. Both A and B are `True`. The fixture supplies an independent proof of the negation of R. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  R is only sufficient for A ↔ B ✓
  R is false at `n := 0`; R being false does not settle A ↔ B ✓
  Recorded details:
```json
{
  "alignment_complete": false,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": {
    "axioms": [],
    "cert_kind": "negated_residual_formula",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ (n : ℕ), n ≠ 0"
  },
  "exact_target_cert": null,
  "exactness": "LOSSY",
  "ops_applied": [],
  "raw_ast_nodes": 0,
  "refute_assignments": [
    {
      "type": "Nat",
      "value": "0",
      "var": "n"
    }
  ],
  "refute_status": "REFUTED_IN_DOMAIN",
  "refute_witness": null,
  "refuted": true,
  "residual_ast_nodes": null,
  "residual_stmt": "∀ (n : ℕ), n ≠ 0",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [],
    "cert_kind": "residual_suff_lossy",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), n ≠ 0) → (True ↔ True)"
  },
  "target_kind": "CLOSED_IFF"
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 12. Off-domain residual

Validation suite `valid6`, record `valid_0422`.

~~~~text
Verdict: Undecided as whole statements. Conclusions differ without assuming the premises ✓
Recorded details:
```json
{
  "certificate": null,
  "method": "exhausted",
  "verdict": "UNKNOWN"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": null,
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": false,
  "has_equiv_cert": false,
  "status": "NEITHER_PROVED"
}
```

Difference
  Premises: no difference found.
  Conclusions are disjoint on shared premises ✓
  Conclusions differ without assuming the premises ✓
    Witness: `n := 0` makes A's conclusion true and B's false without assuming the premises.
  Recorded details:
```json
{
  "alignment_note": "aligned (n) ↔ (n) [1/1 alignments unrefuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "UNPROVED",
    "a_conclusion_implies_b_unconditional": "DISPROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (n) ↔ (n)",
    "assumptions_relation_v1": "SAME",
    "b_assumptions_imply_a": "PROVED",
    "b_conclusion_implies_a_on_shared": "UNPROVED",
    "b_conclusion_implies_a_unconditional": "UNPROVED",
    "conclusion_on_shared_domain": "unknown",
    "conclusion_unconditional": "unknown",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "UNKNOWN",
    "conclusions_relation_unconditional_v1": "ONE_WAY_DISPROVED",
    "disjoint_on_shared_domain": false,
    "domain_relation": "equivalent",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "ℕ",
        "var_a": "n",
        "var_b": "n"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "DISPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (n) ↔ (n)",
        "assumptions_relation_v1": "SAME",
        "b_assumptions_imply_a": "PROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": "n := 0",
        "conclusions_relation_on_shared_v1": "MUTUALLY_EXCLUSIVE",
        "conclusions_relation_unconditional_v1": "ONE_WAY_DISPROVED",
        "disjoint_on_shared_domain": true,
        "domain_relation": "equivalent",
        "domain_witness": null,
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ (n : ℕ),\n    ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) → Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "n := 0",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "aligned (n) ↔ (n)",
      "refutation_cert": null,
      "relation": "DISJOINT_CONCLUSIONS",
      "relation_cert": {
        "axioms": [
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "disjoint_shared",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "(∀ (n : ℕ),\n    0 < n ∧ 0 < n →\n      ¬(¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ∧\n          Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1))) ∧\n  ∀ (n : ℕ),\n    0 < n ∧ 0 < n →\n      ¬(¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ∧\n          Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1))"
      }
    }
  ]
}
```

Residual
  R: `∀ (n : ℕ), ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0` (off-domain, not counted as a refutation) ✓
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": "theorem res_lhs : ∀ (n : ℕ), ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) := sorry",
  "beq_rhs_stmt": "theorem res_rhs : ∀ (n : ℕ), Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) := sorry",
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "residual_refuted_exact_target",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬((∀ (n : ℕ), 0 < n ↔ 0 < n) ∧\n    ∀ (n : ℕ),\n      ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔\n        Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1))"
  },
  "exact_target_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "residual_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ),\n    ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔\n      Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)) ↔\n  (∀ (n : ℕ), 0 < n ↔ 0 < n) ∧\n    ∀ (n : ℕ),\n      ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)"
  },
  "exactness": "EXACT",
  "ops_applied": [
    "R_CANCEL_EQUIV_COMPONENT",
    "R_FORALL_CONGR",
    "R_UNIT_NORM"
  ],
  "raw_ast_nodes": 571,
  "refute_assignments": [
    {
      "type": "ℕ",
      "value": "0",
      "var": "n"
    }
  ],
  "refute_status": "REFUTED_OFF_DOMAIN",
  "refute_witness": "n := 0",
  "refuted": false,
  "residual_ast_nodes": 533,
  "residual_stmt": "∀ (n : ℕ),\n  ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)",
  "status": "REDUCED",
  "sufficiency_cert": {
    "axioms": [
      "propext"
    ],
    "cert_kind": "residual_suff_exact_contract",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ),\n    ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔\n      Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)) →\n  ((∀ n > 0, ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)) ↔\n    ∀ {n : ℕ}, n > 0 → Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1))"
  },
  "target_kind": "CONTRACT"
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 13. Some matchings remain undecided

Validation suite `valid6`, record `valid_0439`.

~~~~text
Verdict: B is false ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q → p - 1 ∣ q - 1 → ∀ (n : ℕ), Nat.Prime n → n ∣ p * q → n ∣ q - 1"
  },
  "method": "right-falsified",
  "verdict": "RIGHT_FALSIFIED"
}
```

Each statement
  A  undecided (none found within budget)
  B  false — counterexample: `p := 2`, `q := 3`, `n := 3` ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [
      {
        "type": "ℕ",
        "value": "2",
        "var": "p"
      },
      {
        "type": "ℕ",
        "value": "3",
        "var": "q"
      },
      {
        "type": "ℕ",
        "value": "3",
        "var": "n"
      }
    ],
    "cert_kind": "proved_false",
    "cert_theorem": "¬∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q → p - 1 ∣ q - 1 → ∀ (n : ℕ), Nat.Prime n → n ∣ p * q → n ∣ q - 1",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_false",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "¬∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q → p - 1 ∣ q - 1 → ∀ (n : ℕ), Nat.Prime n → n ∣ p * q → n ∣ q - 1"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "REFUTED_FALSE",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": "p := 2, q := 3, n := 3"
  }
}
```

Relation
  A → B open.
  B → A holds trivially because B is false.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED_TRIVIALLY",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q → p - 1 ∣ q - 1 → ∀ (n : ℕ), Nat.Prime n → n ∣ p * q → n ∣ q - 1"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "RIGHT_FALSIFIED"
}
```

Difference
  Premises differ under 2 of 6 ways of matching the variables (B covers cases that A excludes); 4 are undecided among the remaining matchings ✓
    Witness: `p := 2`, `q := 3`, `n := 2` satisfies B's premises but not A's.
  Conclusions differ without assuming the premises under 3 of 6 ways of matching the variables; 3 are undecided among the remaining matchings ✓
    Witness: `p := 1`, `q := 2`, `n := 3` makes A's conclusion true and B's false without assuming the premises.
    Witness: `p := 0`, `q := 3`, `n := 2` makes B's conclusion true and A's false without assuming the premises.
  Counts are per finding. Each matching is counted once per line.
  Recorded details:
```json
{
  "alignment_note": "permuted (q, p, n) ↔ (p, q, n) [4/6 alignments unrefuted]",
  "alignments_checked": 6,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "UNPROVED",
    "a_conclusion_implies_b_on_shared": "UNPROVED",
    "a_conclusion_implies_b_unconditional": "DISPROVED",
    "abstract_subject_witness": null,
    "alignment_note": "permuted (q, p, n) ↔ (p, q, n)",
    "assumptions_relation_v1": "UNKNOWN",
    "b_assumptions_imply_a": "UNPROVED",
    "b_conclusion_implies_a_on_shared": "UNPROVED",
    "b_conclusion_implies_a_unconditional": "DISPROVED",
    "conclusion_on_shared_domain": "unknown",
    "conclusion_unconditional": "incomparable",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "UNKNOWN",
    "conclusions_relation_unconditional_v1": "INCOMPARABLE",
    "disjoint_on_shared_domain": false,
    "domain_relation": "unknown",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "ℕ",
        "var_a": "q",
        "var_b": "p"
      },
      {
        "type": "ℕ",
        "var_a": "p",
        "var_b": "q"
      },
      {
        "type": "ℕ",
        "var_a": "n",
        "var_b": "n"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "DISPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (p, q, n) ↔ (p, q, n)",
        "assumptions_relation_v1": "ONE_WAY_DISPROVED",
        "b_assumptions_imply_a": "DISPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "DISPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "incomparable",
        "conclusion_witness": "p := 1, q := 2, n := 3",
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "INCOMPARABLE",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": "p := 2, q := 3, n := 2",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "2",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "3",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "Classical.choice",
                "Quot.sound",
                "propext"
              ],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ},\n    Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ Nat.Prime n ∧ n ∣ p * q →\n      Nat.Prime p ∧ 2 < p ∧ Nat.Prime q ∧ 2 < q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ n.gcd (p * q) = 1"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "p := 2, q := 3, n := 2",
            "target": "ASSUMPTIONS"
          },
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "1",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "3",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, n ^ (q - 1) ≡ 1 [MOD p * q] → n ∣ q - 1"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "p := 1, q := 2, n := 3",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          },
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "3",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, n ∣ q - 1 → n ^ (q - 1) ≡ 1 [MOD p * q]"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "p := 0, q := 3, n := 2",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "aligned (p, q, n) ↔ (p, q, n)",
      "refutation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "refuted_alignment_component",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ {p q n : ℕ},\n    Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ Nat.Prime n ∧ n ∣ p * q →\n      Nat.Prime p ∧ 2 < p ∧ Nat.Prime q ∧ 2 < q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ n.gcd (p * q) = 1"
      },
      "relation": "NONE",
      "relation_cert": null
    },
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "DISPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (p, n, q) ↔ (p, q, n)",
        "assumptions_relation_v1": "ONE_WAY_DISPROVED",
        "b_assumptions_imply_a": "DISPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "DISPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "incomparable",
        "conclusion_witness": "p := 0, q := 0, n := 2",
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "INCOMPARABLE",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": "p := 2, q := 2, n := 3",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "2",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "3",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "Classical.choice",
                "Quot.sound",
                "propext"
              ],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ},\n    Nat.Prime p ∧ Nat.Prime n ∧ p ≠ n ∧ p - 1 ∣ n - 1 ∧ Nat.Prime q ∧ q ∣ p * n →\n      Nat.Prime p ∧ 2 < p ∧ Nat.Prime q ∧ 2 < q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ n.gcd (p * q) = 1"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "p := 2, q := 2, n := 3",
            "target": "ASSUMPTIONS"
          },
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "0",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, n ^ (q - 1) ≡ 1 [MOD p * q] → q ∣ n - 1"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "p := 0, q := 0, n := 2",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          },
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, q ∣ n - 1 → n ^ (q - 1) ≡ 1 [MOD p * q]"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "p := 0, q := 2, n := 0",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "n"
          }
        ]
      },
      "mapping": "permuted (p, n, q) ↔ (p, q, n)",
      "refutation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "refuted_alignment_component",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ {p q n : ℕ},\n    Nat.Prime p ∧ Nat.Prime n ∧ p ≠ n ∧ p - 1 ∣ n - 1 ∧ Nat.Prime q ∧ q ∣ p * n →\n      Nat.Prime p ∧ 2 < p ∧ Nat.Prime q ∧ 2 < q ∧ p ≠ q ∧ p - 1 ∣ q - 1 ∧ n.gcd (p * q) = 1"
      },
      "relation": "NONE",
      "relation_cert": null
    },
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "DISPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (q, p, n) ↔ (p, q, n)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "DISPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "incomparable",
        "conclusion_witness": "p := 2, q := 0, n := 0",
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "INCOMPARABLE",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "2",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "0",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, n ^ (q - 1) ≡ 1 [MOD p * q] → n ∣ p - 1"
            },
            "fails_in": "B",
            "holds_in": "A",
            "label": "p := 2, q := 0, n := 0",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          },
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "p"
              },
              {
                "type": "ℕ",
                "value": "2",
                "var": "q"
              },
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [
                "propext"
              ],
              "cert_kind": "conclusion_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ {p q n : ℕ}, n ∣ p - 1 → n ^ (q - 1) ≡ 1 [MOD p * q]"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "p := 0, q := 2, n := 0",
            "target": "CONCLUSIONS_UNCONDITIONAL"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "permuted (q, p, n) ↔ (p, q, n)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    },
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "UNPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (q, n, p) ↔ (p, q, n)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "UNKNOWN",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "n"
          }
        ]
      },
      "mapping": "permuted (q, n, p) ↔ (p, q, n)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    },
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "UNPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (n, q, p) ↔ (p, q, n)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "UNKNOWN",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "n"
          }
        ]
      },
      "mapping": "permuted (n, q, p) ↔ (p, q, n)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    },
    {
      "components": {
        "a_assumptions_imply_b": "UNPROVED",
        "a_conclusion_implies_b_on_shared": "UNPROVED",
        "a_conclusion_implies_b_unconditional": "UNPROVED",
        "abstract_subject_witness": null,
        "alignment_note": "permuted (n, p, q) ↔ (p, q, n)",
        "assumptions_relation_v1": "UNKNOWN",
        "b_assumptions_imply_a": "UNPROVED",
        "b_conclusion_implies_a_on_shared": "UNPROVED",
        "b_conclusion_implies_a_unconditional": "UNPROVED",
        "conclusion_on_shared_domain": "unknown",
        "conclusion_unconditional": "unknown",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "UNKNOWN",
        "conclusions_relation_unconditional_v1": "UNKNOWN",
        "disjoint_on_shared_domain": false,
        "domain_relation": "unknown",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "p"
          },
          {
            "type": "ℕ",
            "var_a": "p",
            "var_b": "q"
          },
          {
            "type": "ℕ",
            "var_a": "q",
            "var_b": "n"
          }
        ]
      },
      "mapping": "permuted (n, p, q) ↔ (p, q, n)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  Not applicable: no residual was required.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 383,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "NOT_APPLICABLE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 14. Decomposition fallback

Validation suite `valid6`, record `valid_1147`.

~~~~text
Verdict: Undecided as whole statements. A and B could not be aligned
Recorded details:
```json
{
  "certificate": null,
  "method": "exhausted",
  "verdict": "UNKNOWN"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "UNPROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": null,
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": false,
  "has_equiv_cert": false,
  "status": "NEITHER_PROVED"
}
```

Difference
  Not applicable: the statements could not be aligned.
  Decomposition did not pass kernel checking for B.
  Recorded details:
```json
{
  "alignment_note": "unaligned (incompatible binder signature)",
  "alignments_checked": 0,
  "all_alignments_complete": false,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_complete": false,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 1187,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "UNREDUCED",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not aligned: a variable type or conclusion depends on a premise proof. All matchings were checked.
  Variables
    A: `F : Type u_1`
    B: `p : ℕ`
  Instances
    A: `inst✝¹ : Field F`, `inst✝ : Fintype F`
    B: none
  Premises
    A: `hF : Fintype.card F = 7`
    B: `inst✝ : Nat.Prime p`, `hp : p ≠ 2`
  Conclusion
    A: `Irreducible (Polynomial.X ^ 2 + 1)`
    B: `Irreducible (Polynomial.X ^ 2 + 1)` (depends on `inst✝`)
  Decomposition did not pass kernel checking for B.
  Recorded details:
```json
{
  "enumeration_exhausted": true,
  "left": {
    "conclusion": "Irreducible (Polynomial.X ^ 2 + 1)",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝¹",
        "type": "Field F"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝",
        "type": "Fintype F"
      }
    ],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "hF",
        "type": "Fintype.card F = 7"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "F",
        "type": "Type u_1"
      }
    ]
  },
  "reason": "premise_proof_dependency",
  "right": {
    "conclusion": "Irreducible (Polynomial.X ^ 2 + 1)",
    "conclusion_depends_on_premise_proofs": [
      "inst✝"
    ],
    "instances": [],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝",
        "type": "Nat.Prime p"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "hp",
        "type": "p ≠ 2"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "p",
        "type": "ℕ"
      }
    ]
  }
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 15. Equivalence with a recorded advisory

Native v2 rerun of FormalRx record `frx_pair_formalrx_2816`. A includes the premise `hn : 0 < n`. B omits it. The report explains that the proof compares the two statements as a whole.

~~~~text
Verdict: A ↔ B proved ✓. Their premises differ ✓
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "oracle_biconditional",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n → (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n) ↔\n  ∀ (n : ℕ), (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n"
  },
  "method": "oracle-biconditional",
  "verdict": "EQUIVALENT"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓
  Caution: The proof compares A and B as whole statements.
  Recorded details:
```json
{
  "a_implies_b": "PROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_relevant_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n → (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n) →\n  ∀ (n : ℕ), (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n"
  },
  "a_implies_b_proved_directly": true,
  "advisory_warning": "The equivalence certificate compares the closed propositions.",
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_aligned_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n) →\n  ∀ (n : ℕ), 0 < n → (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "oracle_biconditional",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n → (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n) ↔\n  ∀ (n : ℕ), (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n"
  },
  "equiv_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "oracle_biconditional",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ (n : ℕ), 0 < n → (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n) ↔\n  ∀ (n : ℕ), (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) ≥ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n"
  },
  "equiv_cert_kind": "oracle_biconditional",
  "equiv_proved_directly": true,
  "equivalence_tier": "CLOSED_LOGIC_ONLY",
  "has_a_implies_b_cert": true,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": true,
  "status": "EQUIVALENT"
}
```

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (n) ↔ (n) [all 1/1 alignments refuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": true,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (n) ↔ (n)",
    "assumptions_relation_v1": "B_BROADER",
    "b_assumptions_imply_a": "DISPROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "right_broader",
    "domain_witness": "n := 0",
    "separation_witnesses": [
      {
        "assignment": [
          {
            "type": "ℕ",
            "value": "0",
            "var": "n"
          }
        ],
        "certificate": {
          "axioms": [],
          "cert_kind": "domain_witness",
          "kernel_verified": true,
          "level_params": [],
          "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
          "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
        },
        "fails_in": "A",
        "holds_in": "B",
        "label": "n := 0",
        "target": "ASSUMPTIONS"
      }
    ],
    "variable_map": [
      {
        "type": "ℕ",
        "var_a": "n",
        "var_b": "n"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (n) ↔ (n)",
        "assumptions_relation_v1": "B_BROADER",
        "b_assumptions_imply_a": "DISPROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "right_broader",
        "domain_witness": "n := 0",
        "separation_witnesses": [
          {
            "assignment": [
              {
                "type": "ℕ",
                "value": "0",
                "var": "n"
              }
            ],
            "certificate": {
              "axioms": [],
              "cert_kind": "domain_witness",
              "kernel_verified": true,
              "level_params": [],
              "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
              "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
            },
            "fails_in": "A",
            "holds_in": "B",
            "label": "n := 0",
            "target": "ASSUMPTIONS"
          }
        ],
        "variable_map": [
          {
            "type": "ℕ",
            "var_a": "n",
            "var_b": "n"
          }
        ]
      },
      "mapping": "aligned (n) ↔ (n)",
      "refutation_cert": {
        "axioms": [],
        "cert_kind": "domain_witness",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "¬∀ (n : ℕ), True → 0 < n"
      },
      "relation": "RIGHT_BROADER_DOMAIN",
      "relation_cert": {
        "axioms": [
          "Classical.choice",
          "Quot.sound",
          "propext"
        ],
        "cert_kind": "domain_subsumes",
        "kernel_verified": true,
        "level_params": [],
        "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
        "theorem_type": "(∀ (n : ℕ), 0 < n → True) ∧\n  (¬∀ (n : ℕ), True → 0 < n) ∧\n    ∀ (n : ℕ),\n      0 < n ∧ True →\n        (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n ≤ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1) →\n          (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i)) / n ≤ (∑ i ∈ Finset.Icc 1 n, 1 / (2 * i - 1)) / (n + 1)"
      }
    }
  ]
}
```

Residual
  Not applicable: equivalence is already established.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 515,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": 1,
  "residual_stmt": "True",
  "status": "TRIVIAL_TRUE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 16. A universe-specialized refutation

Validation suite `valid6`, record `valid_0847`.

~~~~text
Verdict: B is false (universe specialization for B) ✓. A and B could not be aligned
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ {α : Prop}, Uncountable α"
  },
  "method": "right-falsified",
  "verdict": "RIGHT_FALSIFIED"
}
```

Each statement
  A  undecided (none found within budget)
  B  false at the certified universe specialization — counterexample: `α := False` ✓
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [
      {
        "type": "Prop",
        "value": "False",
        "var": "α"
      }
    ],
    "cert_kind": "proved_false",
    "cert_theorem": "¬∀ {α : Prop}, Uncountable α",
    "certificate": {
      "axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "cert_kind": "proved_false",
      "kernel_verified": true,
      "level_params": [],
      "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
      "theorem_type": "¬∀ {α : Prop}, Uncountable α"
    },
    "has_cert": true,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": "standalone",
    "status": "REFUTED_FALSE",
    "tactic": null,
    "universe_specialized": true,
    "vacuity_certificate": null,
    "witness": "α := False"
  }
}
```

Relation
  A → B open.
  B → A holds trivially because B is false at the certified universe specialization.
  No direct proof of A ↔ B was found.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED_TRIVIALLY",
  "b_implies_a_by_truth": true,
  "b_implies_a_cert": null,
  "b_implies_a_proved_directly": false,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "right_falsified",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "¬∀ {α : Prop}, Uncountable α"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": false,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "RIGHT_FALSIFIED"
}
```

Difference
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_note": "unaligned (incompatible binder signature)",
  "alignments_checked": 0,
  "all_alignments_complete": false,
  "all_alignments_refuted": false,
  "component_diff": null,
  "correspondences": []
}
```

Residual
  Not applicable: the statements could not be aligned.
  Recorded details:
```json
{
  "alignment_complete": true,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 63,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "NOT_APPLICABLE",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not aligned: different numbers of variables (A: 2, B: 1). All matchings were checked.
  Variables
    A: `X : Type u_1`, `x : X`
    B: `α : Sort u_1`
  Instances
    A: `inst✝¹ : MetricSpace X`, `inst✝ : ConnectedSpace X`
    B: none
  Premises
    A: `hx : ∃ y, x ≠ y`
    B: none
  Conclusion
    A: `¬Countable ↑Set.univ`
    B: `Uncountable α`
  Recorded details:
```json
{
  "enumeration_exhausted": true,
  "left": {
    "conclusion": "¬Countable ↑Set.univ",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝¹",
        "type": "MetricSpace X"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "inst✝",
        "type": "ConnectedSpace X"
      }
    ],
    "premises": [
      {
        "depends_on_premise_proofs": [],
        "name": "hx",
        "type": "∃ y, x ≠ y"
      }
    ],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "X",
        "type": "Type u_1"
      },
      {
        "depends_on_premise_proofs": [],
        "name": "x",
        "type": "X"
      }
    ]
  },
  "reason": "object_variable_count_mismatch",
  "right": {
    "conclusion": "Uncountable α",
    "conclusion_depends_on_premise_proofs": [],
    "instances": [],
    "premises": [],
    "variables": [
      {
        "depends_on_premise_proofs": [],
        "name": "α",
        "type": "Sort u_1"
      }
    ]
  }
}
```

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 17. An implication with a specialized premise

Validation suite `valid6`, record `valid_1471`.

~~~~text
Verdict: B → A proved with a universe-specialized premise ✓, A → B open
Recorded details:
```json
{
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_level_specialized_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X Y : Type} [inst : MetricSpace X] [inst_1 : MetricSpace Y] (f : X → Y),\n    Continuous f → ∀ (E : Set X), f '' closure E ⊆ closure (f '' E)) →\n  ∀ {α : Type} [inst : MetricSpace α] {β : Type} [inst_1 : MetricSpace β] (f : α → β),\n    Continuous f → ∀ (x : Set α), f '' closure x ⊆ closure (f '' x)"
  },
  "method": "level-specialized-implication",
  "verdict": "IMPLIES_RIGHT_ONLY"
}
```

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)
  Recorded details:
```json
{
  "left": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  },
  "right": {
    "assignments": [],
    "cert_kind": null,
    "cert_theorem": null,
    "certificate": null,
    "has_cert": false,
    "is_vacuous": false,
    "normalization_fallback": false,
    "source": null,
    "status": "OPEN",
    "tactic": null,
    "universe_specialized": false,
    "vacuity_certificate": null,
    "witness": null
  }
}
```

Relation
  A → B open.
  B → A proved with a universe-specialized premise ✓
  No direct proof of A ↔ B at general universes was found.
  A universe-specialized equivalence certificate is recorded separately.
  Recorded details:
```json
{
  "a_implies_b": "UNPROVED",
  "a_implies_b_by_truth": false,
  "a_implies_b_cert": null,
  "a_implies_b_proved_directly": false,
  "advisory_warning": null,
  "b_implies_a": "PROVED",
  "b_implies_a_by_truth": false,
  "b_implies_a_cert": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_level_specialized_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X Y : Type} [inst : MetricSpace X] [inst_1 : MetricSpace Y] (f : X → Y),\n    Continuous f → ∀ (E : Set X), f '' closure E ⊆ closure (f '' E)) →\n  ∀ {α : Type} [inst : MetricSpace α] {β : Type} [inst_1 : MetricSpace β] (f : α → β),\n    Continuous f → ∀ (x : Set α), f '' closure x ⊆ closure (f '' x)"
  },
  "b_implies_a_proved_directly": true,
  "certificate": {
    "axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "cert_kind": "one_way_level_specialized_imp",
    "kernel_verified": true,
    "level_params": [],
    "proof_summary": "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified",
    "theorem_type": "(∀ {X Y : Type} [inst : MetricSpace X] [inst_1 : MetricSpace Y] (f : X → Y),\n    Continuous f → ∀ (E : Set X), f '' closure E ⊆ closure (f '' E)) →\n  ∀ {α : Type} [inst : MetricSpace α] {β : Type} [inst_1 : MetricSpace β] (f : α → β),\n    Continuous f → ∀ (x : Set α), f '' closure x ⊆ closure (f '' x)"
  },
  "equiv_cert": null,
  "equiv_cert_kind": null,
  "equiv_proved_directly": false,
  "equivalence_tier": null,
  "has_a_implies_b_cert": false,
  "has_b_implies_a_cert": true,
  "has_certificate": true,
  "has_equiv_cert": false,
  "status": "B_IMPLIES_A_REVERSE_OPEN"
}
```

Difference
  Premises: no difference found.
  Conclusions: no difference found.
  Recorded details:
```json
{
  "alignment_note": "aligned (α, β, f, x) ↔ (X, Y, f, E) [1/1 alignments unrefuted]",
  "alignments_checked": 1,
  "all_alignments_complete": true,
  "all_alignments_refuted": false,
  "component_diff": {
    "a_assumptions_imply_b": "PROVED",
    "a_conclusion_implies_b_on_shared": "PROVED",
    "a_conclusion_implies_b_unconditional": "PROVED",
    "abstract_subject_witness": null,
    "alignment_note": "aligned (α, β, f, x) ↔ (X, Y, f, E)",
    "assumptions_relation_v1": "SAME",
    "b_assumptions_imply_a": "PROVED",
    "b_conclusion_implies_a_on_shared": "PROVED",
    "b_conclusion_implies_a_unconditional": "PROVED",
    "conclusion_on_shared_domain": "equivalent",
    "conclusion_unconditional": "equivalent",
    "conclusion_witness": null,
    "conclusions_relation_on_shared_v1": "SAME",
    "conclusions_relation_unconditional_v1": "SAME",
    "disjoint_on_shared_domain": false,
    "domain_relation": "equivalent",
    "domain_witness": null,
    "separation_witnesses": [],
    "variable_map": [
      {
        "type": "Type",
        "var_a": "α",
        "var_b": "X"
      },
      {
        "type": "Type",
        "var_a": "β",
        "var_b": "Y"
      },
      {
        "type": "α → β",
        "var_a": "f",
        "var_b": "f"
      },
      {
        "type": "Set α",
        "var_a": "x",
        "var_b": "E"
      }
    ]
  },
  "correspondences": [
    {
      "components": {
        "a_assumptions_imply_b": "PROVED",
        "a_conclusion_implies_b_on_shared": "PROVED",
        "a_conclusion_implies_b_unconditional": "PROVED",
        "abstract_subject_witness": null,
        "alignment_note": "aligned (α, β, f, x) ↔ (X, Y, f, E)",
        "assumptions_relation_v1": "SAME",
        "b_assumptions_imply_a": "PROVED",
        "b_conclusion_implies_a_on_shared": "PROVED",
        "b_conclusion_implies_a_unconditional": "PROVED",
        "conclusion_on_shared_domain": "equivalent",
        "conclusion_unconditional": "equivalent",
        "conclusion_witness": null,
        "conclusions_relation_on_shared_v1": "SAME",
        "conclusions_relation_unconditional_v1": "SAME",
        "disjoint_on_shared_domain": false,
        "domain_relation": "equivalent",
        "domain_witness": null,
        "separation_witnesses": [],
        "variable_map": [
          {
            "type": "Type",
            "var_a": "α",
            "var_b": "X"
          },
          {
            "type": "Type",
            "var_a": "β",
            "var_b": "Y"
          },
          {
            "type": "α → β",
            "var_a": "f",
            "var_b": "f"
          },
          {
            "type": "Set α",
            "var_a": "x",
            "var_b": "E"
          }
        ]
      },
      "mapping": "aligned (α, β, f, x) ↔ (X, Y, f, E)",
      "refutation_cert": null,
      "relation": "NONE",
      "relation_cert": null
    }
  ]
}
```

Residual
  No smaller certified residual was found.
  Recorded details:
```json
{
  "alignment_complete": false,
  "beq_lhs_stmt": null,
  "beq_rhs_stmt": null,
  "compact_lossy_ast_nodes": null,
  "compact_lossy_cert": null,
  "compact_lossy_ops": [],
  "compact_lossy_stmt": null,
  "exact_refute_cert": null,
  "exact_target_cert": null,
  "exactness": null,
  "ops_applied": [],
  "raw_ast_nodes": 245,
  "refute_assignments": [],
  "refute_status": null,
  "refute_witness": null,
  "refuted": false,
  "residual_ast_nodes": null,
  "residual_stmt": null,
  "status": "UNREDUCED",
  "sufficiency_cert": null,
  "target_kind": null
}
```

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 18. Compilation failure

Validation suite `valid6`, record `valid_0051`.

~~~~text
Input: B failed to compile; no result available.
~~~~

## 19. Environment skipped

Validation suite `valid6`, record `valid_0540`.

~~~~text
Input: the environment for A could not be prepared; no result available.
~~~~

## 20. Watchdog timeout

Archived runtime status `WATCHDOG_TIMEOUT_35M` in `Imo1983P3-4`. These compatibility examples use historical failure records.

~~~~text
Input: comparison timed out; no result available.
~~~~

## 21. Worker exit with a signal

Archived runtime status `CRASH_RC_-9` in `Imo1978P5-1`. These compatibility examples use historical failure records.

~~~~text
Input: comparison process exited unexpectedly; no result available.
~~~~

## 22. Supervised process crash

Archived runtime status `PROCESS_CRASHED` in `frx_pair_formalrx_0833`. These compatibility examples use historical failure records.

~~~~text
Input: comparison process exited unexpectedly; no result available.
~~~~
