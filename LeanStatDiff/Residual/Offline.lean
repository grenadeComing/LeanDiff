import LeanStatDiff.Residual.Evidence

/-! Data-only proof cache for controlled ablations. A cache hit cannot certify a result.
    Rebuild expected goals from the current alignment, then verify the recovered terms.
    The ordinary engine has no file I/O here. -/
open Lean Meta Elab Term
namespace LeanStatDiff.Offline

abbrev Key := List (String × Option Nat)

private def nameKey : Name → Key
  | .anonymous => []
  | .str p s => (s,none) :: nameKey p
  | .num p n => ("",some n) :: nameKey p

private def keyName : Key → Name
  | [] => .anonymous
  | (s,none)::xs => .str (keyName xs) s
  | (_,some n)::xs => .num (keyName xs) n

inductive U where
  | zero | succ (a : U) | max (a b : U) | imax (a b : U) | param (x : Key)
  deriving ToJson, FromJson, Inhabited

private def saveLevel : Level → U
  | .zero => .zero
  | .succ a => .succ (saveLevel a)
  | .max a b => .max (saveLevel a) (saveLevel b)
  | .imax a b => .imax (saveLevel a) (saveLevel b)
  | .param n => .param (nameKey n)
  | .mvar _ => panic! "open level in proof cache"

private def loadLevel : U → Level
  | .zero => .zero
  | .succ a => .succ (loadLevel a)
  | .max a b => .max (loadLevel a) (loadLevel b)
  | .imax a b => .imax (loadLevel a) (loadLevel b)
  | .param k => .param (keyName k)

inductive Node where
  | bvar (i : Nat)
  | sort (u : U)
  | const (k : Key) (us : List U)
  | app (f a : Nat)
  | binder (lambda : Bool) (t b : Nat)
  | decl (t v b : Nat) (nondep : Bool)
  | num (n : Nat)
  | str (s : String)
  | proj (k : Key) (idx v : Nat)
  deriving ToJson, FromJson, Inhabited

structure Graph where
  memo : Std.HashMap Expr Nat := {}
  nodes : Array Node := #[]
  deriving Inhabited

private partial def storeExpr (e : Expr) : StateT Graph (Except String) Nat := do
  if let some i := (← get).memo[e]? then return i
  let node : Node ← match e with
    | .bvar i => pure (.bvar i)
    | .sort l => pure (.sort (saveLevel l))
    | .const k us => pure (.const (nameKey k) (us.map saveLevel))
    | .app f a => do pure (.app (← storeExpr f) (← storeExpr a))
    | .lam _ t b _ => do pure (.binder true (← storeExpr t) (← storeExpr b))
    | .forallE _ t b _ => do pure (.binder false (← storeExpr t) (← storeExpr b))
    | .letE _ t v b nd => do pure (.decl (← storeExpr t) (← storeExpr v) (← storeExpr b) nd)
    | .lit (.natVal n) => pure (.num n)
    | .lit (.strVal s) => pure (.str s)
    | .proj k i v => do pure (.proj (nameKey k) i (← storeExpr v))
    | .mdata _ v => return ← storeExpr v
    | _ => throw "open expression in proof cache"
  let i := (← get).nodes.size
  modify fun g => { memo := g.memo.insert e i, nodes := g.nodes.push node }
  return i

private def fetch (es : Array Expr) (i : Nat) : Except String Expr := do
  let some e := es[i]? | throw "invalid cache graph edge"
  return e

private def restore (es : Array Expr) : Node → Except String Expr
  | .bvar i => pure (mkBVar i)
  | .sort u => pure (mkSort (loadLevel u))
  | .const k us => pure (mkConst (keyName k) (us.map loadLevel))
  | .app f a => do return mkApp (← fetch es f) (← fetch es a)
  | .binder l t b => do
    let ty ← fetch es t
    let body ← fetch es b
    return if l then mkLambda `x .default ty body else mkForall `x .default ty body
  | .decl t v b nd => do return mkLet `x (← fetch es t) (← fetch es v) (← fetch es b) nd
  | .num n => pure (mkRawNatLit n)
  | .str s => pure (mkStrLit s)
  | .proj k i v => do return mkProj (keyName k) i (← fetch es v)

structure Index where
  part : EvidenceComponent
  rev : Bool
  neg : Bool
  goal : Nat
  proof : Nat
  point : Option (Array Nat × Nat)
  deriving ToJson, FromJson

structure Packet where
  nodes : Array Node
  entries : Array (Array Index)
  deriving ToJson, FromJson

def encode (arr : Array CandidateEvidence) : Except String String := do
  let build : StateT Graph (Except String) (Array (Array Index)) := arr.mapM fun e =>
    e.facts.mapM fun f => do
      if f.goal.hasMVar || f.proof.hasMVar then throw "open level"
      let goal ← storeExpr f.goal
      let proof ← storeExpr f.proof
      let point ← f.point?.mapM fun w => do
        return (← w.args.mapM storeExpr,← storeExpr w.proof)
      return { part := f.component, rev := f.reverse, neg := f.negative, goal, proof, point }
  let (entries,g) ← build.run {}
  return (toJson ({entries, nodes := g.nodes} : Packet)).compress

def decode (src : String) : Except String (Array CandidateEvidence) := do
  let p : Packet ← fromJson? (← Json.parse src)
  let mut es := #[]
  for n in p.nodes do es := es.push (← restore es n)
  p.entries.mapM fun xs => do
    let facts ← xs.mapM fun f => do
      let point? ← f.point.mapM fun (args,i) => do
        return (⟨← args.mapM (fetch es),← fetch es i⟩ : WitnessPoint)
      return ({ component := f.part, reverse := f.rev, negative := f.neg, point?,
                goal := ← fetch es f.goal, proof := ← fetch es f.proof } : DirectionProof)
    return { facts }

def cachePath (dir id : String) : System.FilePath :=
  System.FilePath.mk dir / s!"{hash id}.json"

def checked (cands : Array AlignedCandidate) (src : String) : MetaM (Array CandidateEvidence) := do
  let .ok arr := decode src | throwError "invalid proof cache"
  unless arr.size == cands.size do throwError "candidate count changed"
  let mut validated := #[]
  for (c,e) in cands.zip arr do
    let v ← validateCandidateEvidence c #[e]
    unless v.facts.size == e.facts.size do throwError "rejected proof cache entry"
    unless (e.facts.zip v.facts).all fun (x,y) => x.point?.isSome == y.point?.isSome do
      throwError "point certificate lost during cache round trip"
    validated := validated.push v
  return validated

def prepare (cands : Array AlignedCandidate) (id : String) (write : Bool) :
    TermElabM (Array CandidateEvidence) := do
  let dir ← IO.getEnv "LEANDIFF_GATE_CACHE"
  if let some d := dir then
    let file := cachePath d id
    if !write && (← file.pathExists) then return ← checked cands (← IO.FS.readFile file)
  let mut arr := #[]
  for c in cands do
    let e ← collectCandidateEvidence c
    let v ← validateCandidateEvidence c #[e]
    unless e.facts.size == v.facts.size do throwError "candidate direction failed validation"
    arr := arr.push v
  if let some d := dir then
    let .ok src := encode arr | throwError "cannot serialize closed evidence"
    let fresh ← checked cands src
    IO.FS.writeFile (cachePath d id) src
    return fresh
  return arr
end LeanStatDiff.Offline
