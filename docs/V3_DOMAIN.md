# Guarded residuals and local plugin interfaces

## Statement contracts

For each complete alignment π with a shared dependent telescope x, write H = ∀ x, P₁ ↔ P₂ and K = Q₁ ↔ Q₂. Preserve the order of all candidate alignments. The outer connective in each of A, B and L is a disjunction over this same ordered list.

| Name | Branch or closed statement | Positive implication |
|---|---|---|
| A | H ∧ (∀ x, K) | B |
| B | H ∧ (∀ x, (P₁ ∧ P₂) → K) | L |
| L | ∀ x, ((P₁ → Q₁) ↔ (P₂ → Q₂)) | E |
| E | Original closed equivalence S₁ ↔ S₂ | |

Each arrow has a separate Lean certificate. Thus a negative B certifies negative A. It leaves L, E and the truth values of the two original statements unresolved. A failed proof search supplies no negative evidence. A negative A alone leaves B unresolved. An independent certificate of positive B can coexist with a negative A. Separating the predicates outside the shared domain does not by itself establish a translation error.

Given H, either premise alone suffices to guard K. Choose the smaller premise AST, breaking ties to the left. The equality for this choice is applied to the whole branch before the outer disjunction. If both shared-domain directions are certified, discharge the original two-premise component before the single-guard conversion. The cap is always the size of the disjunction of the uncompressed single-guard forms. Report R/B with the symmetric B as denominator, plus R/A and R/E. Equality with the cap does not count as compression. A surviving pair of components with no overall shrink is `split_only`. To prove the disjunction, prove all surviving components in the same branch and inject that branch. To refute, refute at least one component of each alignment and use `Or.elim`. A partial result from separate alignments cannot be combined to prove either claim.

## Modes and observations

- `LEANDIFF_TARGET=B` is the default. `B_RAW` retains the symmetric B. `B_BASIC` chooses one guard and cancels definitionally equal components. `B` additionally uses validated evidence, the earlier exact simplifications and the five enabled rules. All profiles share the same ordered alignments, cached proof inputs when available and branch solver. Raw and basic may reuse existing separations in the solver without rewriting their goals. The isolated arm is `exp-b --arm residual`. Legacy direct and split arms are controls on A only.
- The main engine gates canonicalization and residual generation on the same initial verdict. Only `unknown`, `impliesLeftOnly` and `impliesRightOnly` qualify. An initial `equivalent` returns `TRIVIAL_TRUE`. All other closed verdicts return `NOT_APPLICABLE`. A later pass on individual statements can change the final verdict after a valid residual was generated. For example FormalRx 6132 finishes with `BOTH_TRUE` and an open guarded comparison.
- `LEANDIFF_TARGET=A` asks for a separate certifiable global comparison. For an eligible B comparison, `LEANDIFF_AUDIT_A` defaults to `1`. It tries to assemble a certificate of ¬A using existing separation proofs across all alignments. Setting it to `0` disables only this extra diagnostic. Neither setting bypasses the initial verdict gate. The implication from certified ¬B to ¬A remains active. A validated unconditional separation can seed rechecking. A conclusion separation for B requires both premises at the same typed point. Keep this distinct from a premise separation or a disjunctive separation with no recovered point.
- In §6.1 use `scripts.judge_v3.build_evidence_arms`. The statement labels A and B in the rendered text denote the two inputs. An unrestricted difference alone does not refute the guarded comparison or the original closed equivalence. A verified guarded separation is shown even for `SPLIT_ONLY`. The extra open-R condition requires an exact pending residual smaller than both the single-guard cap and the original closed equivalence. The second bound is a presentation filter only.
- `LEANDIFF_GATE_TRACE=1` emits the alignment manifest and a generation record after checking R ↔ target and R → E. It permits reporting sizes for a later solver timeout. Timed out attempts never count as solved. The controlled arm does not separately classify the original truth values. Its two `NOT_RUN` entries refer to that omission. The normal engine reports the original statements independently.
- The existing sufficient-only compact variant can support positive proofs of E. Never lift a negation of it to B or E.

## Typed witness plugin

The trusted input is the actual ordered list of Lean candidates and the actual B expression. The external provider supplies one record per alignment, in that order. A record identifies the separated component (premise or shared conclusion), the direction (forward or reverse), the ordered list of closed terms with their expected types and any universe specialization. The host elaborates the terms against successive instantiated telescope domains, including implicit arguments and instances. Do not evaluate arbitrary tool commands or trust printed types. An optional point proof is checked with the same restrictions as all other proofs.

Call `Plugins.acceptWitness` with the resulting `Array Proposal`. For a forward premise witness the point goal is P₁ ∧ ¬P₂. For a forward conclusion witness it is ((P₁ ∧ P₂) ∧ Q₁) ∧ ¬Q₂. Reverse swaps the tested sides. The host attempts reconstruction if no proof is supplied. It rechecks the entire assignment, verifies the negative branch term, checks the assembled disjunction against the supplied B and certifies its negation. A zero-level witness yields only a zero-level negative certificate. Failure returns no certificate. Group the output assignments by alignment. An existential proof without recoverable arguments can prove a negative while leaving `concreteWitness` empty.

## Prover and refuter plugin

Set `LEANDIFF_EXPORT_B=1` with the full B residual arm to obtain `diagnostics.solver_export`. Its `arms` array is ordered T_B, R_basic,B, R_full,B. The producer checks the basic and full target terms for definitional equality. All three presentations share one auxiliary closure. Exclude reference theorems and proof bodies. Public protected symbols are typed variables. Restore the private symbols before checking a reply about the original target. Require `verified = true` and one accepted reflexivity certificate per arm. Keep the original header and universe parameters for elaboration. A failed round trip blocks export of the entire triple.

The trusted host retains the exact reduction object for the selected profile and its unmodified Lean environment. Request a proof of R or ¬R as one closed Lean term. Re-elaborate in isolation, restrict declarations and disallow placeholders, new axioms and native evaluation. Instantiate protected parameters in the private environment and call `Plugins.acceptReply` on that original reduction. A positive result certifies R, B and E. A negative result certifies ¬R and ¬B. A level-zero negative stays specialized. A level-zero positive cannot discharge a generic goal. A negative reply by itself does not supply a concrete witness. The witness plugin can certify one separately.

No model client, execution of untrusted submissions, network credentials or billing is part of these local interfaces.
