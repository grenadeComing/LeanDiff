import LeanStatDiff.MathlibEnv
import LeanStatDiff.Types
import LeanStatDiff.Cert
import LeanStatDiff.Canonicalize
import LeanStatDiff.EnvIndex
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample
import LeanStatDiff.Reconstruct
import LeanStatDiff.WellDefined
import LeanStatDiff.Skeleton
import LeanStatDiff.Contract
import LeanStatDiff.Residual
import LeanStatDiff.Engine
import LeanStatDiff.Cluster
import LeanStatDiff.Benchmarks
import LeanStatDiff.MathlibBenchmarks
import LeanStatDiff.PublicAudit
import LeanStatDiff.BatchEval

namespace LeanStatDiff

open Lean Elab Command Term Meta

/--
Interactive command to compare two inline Lean `Prop` statements directly in the editor:
```lean
#stat_diff
  (∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0)
  vs
  (∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0)
```
-/
elab "#stat_diff " t1:term " vs " t2:term : command => liftTermElabM do
  let e1 ← elabType t1
  let e2 ← elabType t2
  synthesizeSyntheticMVarsNoPostponing
  let e1 ← generalizeUniverseMVars e1
  let e2 ← generalizeUniverseMVars e2
  let res ← compareExprs e1 e2
  logInfo m!"{res.prettyPrint}"

/--
Interactive command to compare the statements of two existing declarations (`theorem`/`def`/`axiom`),
preserving universe polymorphism and aligning renamed universe parameters consistently:
```lean
#stat_diff_decl const_on_open_connected const_on_open_buggy
```
-/
elab "#stat_diff_decl " id1:ident id2:ident : command => liftTermElabM do
  let n1 ← realizeGlobalConstNoOverloadWithInfo id1
  let n2 ← realizeGlobalConstNoOverloadWithInfo id2
  let ci1 ← getConstInfo n1
  let ci2 ← getConstInfo n2
  let ty1 := ci1.type
  let ty2 := ci2.type
  let res ← compareExprs ty1 ty2 (some s!"{n1} : {← ppExpr ty1}") (some s!"{n2} : {← ppExpr ty2}")
  logInfo m!"{res.prettyPrint}"

/--
Interactive Cedar-style single-statement sanity and `neverErrors` junk-value hazard check:
```lean
#stat_sanity (∀ x y : ℝ, x / y = 1 → x = y)
```
-/
elab "#stat_sanity " t:term : command => liftTermElabM do
  let e ← elabType t
  synthesizeSyntheticMVarsNoPostponing
  let e ← generalizeUniverseMVars e
  let e ← validatePropExpr e (some "input")
  let san ← withCurrHeartbeats do
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := max ctx.maxHeartbeats (900000 * 1000) }) do
      analyzeSanity e
  logInfo m!"{san.prettyPrint (toString (← ppExpr e))}"

end LeanStatDiff
