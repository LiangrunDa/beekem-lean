module

public import Proofs.BeeKEM.Security.SelectLevelsActual
public import Proofs.BeeKEM.Security.GeneralSelectCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Lineage

open Timing

variable {g : DAG} {qs : List (Query (User m))} {c j k : Nat} {b : User m} {s : View}
    {v : BeeKEM.Sample (User m) P} {u : User m} {τ : Tape P}

def AllPCS (g : DAG) (qs : List (Query (User m))) (c : Nat) (b : User m) (s : View) : Prop :=
  ∀ o ∈ ctou g qs s, PCS g qs c b o

theorem allPCS_iff : AllPCS g qs c b s ↔
    ∀ o ∈ s, IsUpdate qs o → ∃ j ∈ g.atEvent c, Query.update b j ∈ qs ∧ o ∈ g.past j := by
  constructor
  · intro all o seen up
    obtain ⟨a,latest,past⟩ := ctou_covers (g := g) seen up
    obtain ⟨j,rot,before,mem⟩ := all a latest
    exact ⟨j,mem,rot,before_of_at_before past before⟩
  intro all o latest
  obtain ⟨j,mem,rot,before⟩ := all o (ctou_seen latest).1 (ctou_seen latest).2
  exact ⟨j,rot,before,mem⟩

theorem witness_iff (ask : Asked qs c) : Witness g qs c b s ↔ ¬ AllPCS g qs c b s := by
  rw [allPCS_iff,Witness,and_iff_right ask]
  push Not
  simp only

theorem earlier (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (edge : Archive.AncestorEntry v c b (some j)) : j ∈ v.net.dag.atEvent c := by
  obtain ⟨idx,eq,path⟩ := edge
  obtain ⟨_,⟨issued,_⟩,_⟩ := path.causal v.closed v.honest mem sent
  rw [Archive.entry_some eq] at issued
  exact (issued_succ_iff.mp issued).1

theorem AllPCS.later (all : AllPCS g qs c b s) (seen : j ∈ s) (up : IsUpdate qs j) :
    ∃ d ∈ g.atEvent c, Query.update b d ∈ qs ∧ j < d := by
  obtain ⟨d,mem,rot,before⟩ := allPCS_iff.mp all j seen up
  exact ⟨_,mem,rot,g.ranked before⟩

def Review (v : BeeKEM.Sample (User m) P) (c : Nat) (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ b s, Query.compromise b s ∈ qs →
    (Archive.AncestorEntry v c b none →
      AllPCS v.net.dag qs c b s ∨ ¬ JoinsBefore v.net.dag qs c s b →
      k ≤ Scan.later qs s b (Scan.lastAdd qs s b)) ∧
    ∀ j, Archive.AncestorEntry v c b (some j) → j ∈ s → Query.update b j ∈ qs →
      AllPCS v.net.dag qs c b s → k ≤ Scan.issuedAfter qs s b j

variable (log : Roster.Aligned v v.net.dag qs)
    (views : ∀ b s, Query.compromise b s ∈ qs → s ⊆ v.seen ∧ v.net.dag.Closed s)
include log views

theorem Separate.review (sep : Separate v c qs k) : Review v c qs k := by
  intro b s leak
  obtain ⟨sub,closed⟩ := views b s leak
  constructor
  · intro prior _
    exact le_of_not_gt fun small ↦ sep b s leak none
      ((log.initial sub closed).mpr small) prior
  intro j prior seen up _
  exact le_of_not_gt fun small ↦ sep b s leak (some j)
    ((log.rotation sub).mpr ⟨seen,up,small⟩) prior

theorem review_iff (actual : Actual v.net.dag qs) (safe : BeePred v.net.dag k qs)
    (ask : Asked qs c) (mem : c ∈ v.seen) (sent : v.ops c = .update u τ) :
    Review v c qs k ↔ Separate v c qs k := by
  refine ⟨?_,Separate.review log views⟩
  intro check b s leak r held edge
  obtain ⟨sub,closed⟩ := views b s leak
  obtain ⟨first,row⟩ := check b s leak
  cases r with
  | none =>
    have short := (log.initial sub closed).mp held
    apply short.not_ge
    by_cases exception : AllPCS v.net.dag qs c b s ∨ ¬ JoinsBefore v.net.dag qs c s b
    · exact first edge exception
    obtain ⟨later,joins⟩ := not_or.mp exception
    rw [Scan.later_eq]
    exact ((witness_iff ask).mpr later).leaf_count actual safe leak (not_not.mp joins)
  | some j =>
    obtain ⟨seen,up,short⟩ := (log.rotation sub).mp held
    apply short.not_ge
    by_cases all : AllPCS v.net.dag qs c b s
    · exact row j edge seen up all
    refine le_trans ?_ Scan.later_le
    rw [Scan.later_eq]
    exact ((witness_iff ask).mpr all).row_count actual safe leak seen up (earlier mem sent edge)

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
