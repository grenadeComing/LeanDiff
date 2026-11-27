import Lean
import LeanStatDiff.Engine

namespace LeanStatDiff

open Lean Meta Elab Term

structure StmtCluster where
  clusterId : Nat
  representative : String
  memberIndices : Array Nat
  members : Array String
  sanity : SanityReport
  deriving Repr, Inhabited

instance : ToJson StmtCluster where
  toJson c := Json.mkObj [
    ("clusterId", toJson c.clusterId),
    ("representative", toJson c.representative),
    ("voteCount", toJson c.members.size),
    ("memberIndices", toJson c.memberIndices),
    ("members", toJson c.members),
    ("sanity", toJson c.sanity)
  ]

structure ClusterEdge where
  fromCluster : Nat
  toCluster : Nat
  verdict : Verdict
  explanation : String
  witnesses : Array String
  deriving Repr, Inhabited

instance : ToJson ClusterEdge where
  toJson e := Json.mkObj [
    ("fromCluster", toJson e.fromCluster),
    ("toCluster", toJson e.toCluster),
    ("verdict", toJson e.verdict),
    ("explanation", toJson e.explanation),
    ("witnesses", toJson e.witnesses)
  ]

structure ClusterReport where
  totalCandidates : Nat
  vacuousRejected : Array (Nat × String)
  clusters : Array StmtCluster
  edges : Array ClusterEdge
  elapsedMs : Nat
  deriving Repr

instance : ToJson ClusterReport where
  toJson r := Json.mkObj [
    ("totalCandidates", toJson r.totalCandidates),
    ("vacuousRejected", toJson (r.vacuousRejected.map fun (i, s) => Json.mkObj [("index", toJson i), ("stmt", toJson s)])),
    ("clusters", toJson r.clusters),
    ("edges", toJson r.edges),
    ("elapsedMs", toJson r.elapsedMs)
  ]

namespace ClusterReport

def prettyPrint (r : ClusterReport) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push s!"=== Multi-Candidate Statement Clustering ({r.totalCandidates} candidates, {r.elapsedMs} ms) ==="
  if !r.vacuousRejected.isEmpty then
    lines := lines.push s!"[!] Rejected Vacuous Candidates ({r.vacuousRejected.size}):"
    for (idx, st) in r.vacuousRejected do
      lines := lines.push s!"    - #{idx}: {st}"
  lines := lines.push s!"Equivalence Clusters ({r.clusters.size}):"
  for c in r.clusters do
    lines := lines.push s!"  * Cluster C{c.clusterId} ({c.members.size} votes, indices {c.memberIndices.toList}, truth={c.sanity.truthStatus.toSummary}):"
    lines := lines.push s!"      Rep: {c.representative}"
  if !r.edges.isEmpty then
    lines := lines.push "Inter-Cluster Relations:"
    for e in r.edges do
      let witStr := if e.witnesses.isEmpty then "" else s!" | Witnesses: {String.intercalate "; " e.witnesses.toList}"
      lines := lines.push s!"  * C{e.fromCluster} vs C{e.toCluster} -> {e.verdict}: {e.explanation}{witStr}"
  return String.intercalate "\n" lines.toList

end ClusterReport

/-- Group `N` candidate formalizations into equivalence clusters and compute their subsumption graph. -/
def clusterStatements (stmts : Array String) : TermElabM ClusterReport := do
  let t0 ← IO.monoMsNow
  let mut exprs : Array Expr := #[]
  let mut sanities : Array SanityReport := #[]
  for i in [0:stmts.size] do
    let s := stmts[i]!
    let e ← parsePropStringWithSide s (some s!"input #{i + 1}")
    let san ← analyzeSanity e
    exprs := exprs.push e
    sanities := sanities.push san

  let mut vacuous : Array (Nat × String) := #[]
  let mut clusters : Array StmtCluster := #[]
  let mut repExprs : Array Expr := #[]

  for i in [0:stmts.size] do
    let s := stmts[i]!
    let e := exprs[i]!
    let san := sanities[i]!
    if san.isVacuous then
      vacuous := vacuous.push (i, s)
    else
      let mut placed := false
      for cid in [0:clusters.size] do
        if !placed then
          let res ← compareExprs repExprs[cid]! e (some clusters[cid]!.representative) (some s)
          if res.verdict == .equivalent then
            let old := clusters[cid]!
            clusters := clusters.set! cid {
              old with
              memberIndices := old.memberIndices.push i
              members := old.members.push s
            }
            placed := true
      if !placed then
        let newId := clusters.size
        clusters := clusters.push {
          clusterId := newId
          representative := s
          memberIndices := #[i]
          members := #[s]
          sanity := san
        }
        repExprs := repExprs.push e

  let mut edges : Array ClusterEdge := #[]
  for i in [0:clusters.size] do
    for j in [i + 1 : clusters.size] do
      let ci := clusters[i]!
      let cj := clusters[j]!
      let diff ← compareExprs repExprs[i]! repExprs[j]! (some ci.representative) (some cj.representative)
      edges := edges.push {
        fromCluster := ci.clusterId
        toCluster := cj.clusterId
        verdict := diff.verdict
        explanation := diff.explanation
        witnesses := diff.witnesses
      }

  let t1 ← IO.monoMsNow
  return {
    totalCandidates := stmts.size
    vacuousRejected := vacuous
    clusters := clusters
    edges := edges
    elapsedMs := t1 - t0
  }

end LeanStatDiff
