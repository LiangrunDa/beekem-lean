module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileCenter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

open Links (localTest)

theorem test {y : Address m q h} (pos : 0 < D.card)
    (many : Many D fun x ↦ localTest (F x) y (Evidence.byLog q h k t)) :
    localTest (center h D F) y (Evidence.byLog q h k t) := by
  by_contra no
  obtain ⟨x,_,hit⟩ := many.some pos
  obtain ⟨b,link,off⟩ := (Links.fail_step no).resolve_left fun stop ↦ Links.stop_blocks stop hit
  exact off (mark_iff.mpr (many.mono fun _ _ ok ↦ Links.forced (Evidence.byLog_unique link) ok))

theorem valid (pos : 0 < D.card) (ok : ∀ x ∈ D, (Evidence.byLog q h k t).Valid (F x)) :
    (Evidence.byLog q h k t).Valid (center h D F) := by
  apply TracePlan.valid_pack
  intro y mem
  exact test pos ((mem_marks.mp mem).mono fun x hx hit ↦ TracePlan.test_of_mark (ok x hx) hit)

theorem good (pos : 0 < D.card) (ok : ∀ x ∈ D, Good (Evidence.byLog q h k t) i (F x)) :
    Good (Evidence.byLog q h k t) i (center h D F) := by
  refine ⟨valid pos (fun x hx ↦ (ok x hx).1),le_antisymm (cap i) ?_,cap⟩
  by_contra! small
  let l : Fin h := ⟨_,small⟩
  have bad : (center h D F).mark (focus i l) = true := by
    apply mark_iff.mpr
    exact all_many fun x hx ↦ decide_eq_true (l.isLt.trans_eq (ok x hx).2.1.symm)
  exact (Nat.lt_irrefl _) (of_decide_eq_true bad : l.val < (center h D F).keep i)

theorem levels (a : Coord m q) :
    Many D fun x ↦ level (center h D F) a ≤ level (F x) a := by
  cases a with
  | inl u =>
    by_cases yes : (center h D F).initial u = true
    · have high := (mark_iff (y := init u) (h := h) (D := D) (F := F)).mp yes
      refine high.mono fun x _ hit ↦ ?_
      change (F x).initial u = true at hit
      simp [level,yes,hit]
    exact all_many fun x _ ↦ by simp [level,Bool.eq_false_iff.mpr yes]
  | inr j =>
    by_cases high : 0 < (center h D F).keep j
    · let l : Fin h := ⟨_,(Nat.sub_lt high Nat.one_pos).trans_le (cap j)⟩
      have hit : (center h D F).mark (focus j l) = true :=
        decide_eq_true (Nat.sub_lt high Nat.one_pos)
      refine (mark_iff.mp hit).mono fun x _ ok ↦ ?_
      have lt : (center h D F).keep j - 1 < (F x).keep j := of_decide_eq_true ok
      simp only [level]
      omega
    exact all_many fun x _ ↦ (not_lt.mp high).trans (Nat.zero_le _)

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
