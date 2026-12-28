module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

variable {L : Nat}

def extra (s H : Finset (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee H (other s H k i t) * bill H k i t

theorem Expensive.extra_lt {D : Fin N → Table m q}
    (high : Expensive D R w k i t) (few : s.card ≤ R)
    {a : Fin N} (ok : defects (D a) k i t ⊆ s ∪ H) :
    w < extra s H k i t := by
  have clear : bad (D a) s H k i t = ∅ := sdiff_eq_empty_iff_subset.mpr ok
  have low := high a a s H few (by simp [clear])
  simpa only [cost,clear,Separator.fee,card_empty,zero_add,Nat.choose_zero_right,mul_one,extra]
    using low

theorem Expensive.after (high : Expensive (stock m q L) R w k i t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (few : s.card ≤ R) (cheap : extra s H k i t ≤ w) :
    L < afterFee (s ∪ H) k i t := by
  by_contra! small
  have side := (FilterBook.separate (i := i) log hit).mono
    (protect_le (s := s ∪ H)) (read_le (s := s ∪ H))
  obtain ⟨M,mem,ok⟩ := Separator.all q L _ _ side small
  obtain ⟨j,rfl⟩ := FilterBook.in_book mem
  apply (high.extra_lt (a := j.succ.succ) (H := H) few ?_).not_ge cheap
  rw [stock_mask]
  exact flat_iff.mpr ok

theorem Expensive.combined (high : Expensive (stock m q L) R L k i t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (few : s.card ≤ R) (H : Finset (User m)) :
    L < max (extra s H k i t) (afterFee (s ∪ H) k i t) := by
  rcases lt_or_ge L (extra s H k i t) with yes | no
  · exact yes.trans_le (le_max_left ..)
  exact (high.after log hit few no).trans_le (le_max_right ..)

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
