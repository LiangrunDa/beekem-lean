module

public import Proofs.BeeKEM.Security.CommonIntervalClipShared

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {q L m k cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {N : Mask m q}

def split (N : Mask m q) : Grouping.Labels q := fun i ↦ if N.row i then 0 else Fin.last q

def binary (q : Nat) : Rows q 2 where
  entry b i := decide ((i.val = 0) ↔ (b.val = 0))
  pos := by decide

def bit (N : Mask m q) : Fin 2 := if q = 0 ∧ N.row 0 = false then 1 else 0

theorem select_bit (N : Mask m q) (i : Slot q) :
    (binary q).entry (bit N) (split N i) = N.row i := by
  cases q with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    cases h : N.row 0 <;> simp [binary, split, bit, h]
  | succ q => cases h : N.row i <;> simp [binary, split, bit, h]

theorem reconstruct (N : Mask m q) (mark : User m → Bool) (cut : Nat) :
    (suffix (split N) mark cut).mask ((binary q).entry (bit N)) = restrict mark cut N := by
  refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
  change ((suffix (split N) mark cut).mask ((binary q).entry (bit N))).row i =
    (restrict mark cut N).row i
  rw [Bool.eq_iff_iff, suffix_row, select_bit]
  by_cases le : cut ≤ i.val
  · simp [restrict, le, le.not_gt]
  simp [restrict, le, Nat.lt_of_not_ge le]

theorem pair_dense (pass : ValidMask use k t (restrict mark cut N)) :
    ¬ Sample.scarce (clipped mark cut (Grouping.allUsers m (split N)).menu) k use t 4 :=
  dense_of_labels (v := (binary q).entry (bit N)) (d := 2) (s := {0,Fin.last q})
    Finset.card_le_two (fun i _ ↦ by cases eq : N.row i <;> simp [split,eq])
    ((reconstruct N mark cut).symm ▸ pass)

theorem pair_hit (pass : ValidMask use k t (restrict mark cut N)) :
    Hit ((binary q).menu m (split N)) mark cut k use t :=
  ⟨bit N, by rw [Rows.at, reconstruct]; exact pass⟩

variable {X : Type} {P : Suite} {n h : Nat}
    {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    {A : Derived.Tagged P n m q} {start : Starts P m q} {B : Observers P n m q X}
    {C : X → Menu m q 1}

def byMask (C : X → Menu m q 1) (x : X) : Grouping.Labels q := split ((C x).mask 0)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] {S : Sources P Unit}

theorem pair_score (ok : Checked C use k start B D f A S) :
    Scored (abundant (pool (byMask C) m) 4 k use) k start B D f A S := by
  refine ok.mono fun x ready y score ↦ ?_
  obtain ⟨r, pass⟩ := ready y score
  obtain rfl : r = 0 := Subsingleton.elim _ _
  exact pair_dense pass

theorem pair_checked (ok : Checked C use k start B D f A S) :
    Checked (menus (binary q) (byMask C) m) use k start B D f A S := by
  refine ok.mono fun x ready y score ↦ ?_
  obtain ⟨r, pass⟩ := ready y score
  obtain rfl : r = 0 := Subsingleton.elim _ _
  exact pair_hit pass

theorem Enough.pair {R : Rows q L} (good : Enough 4 R)
    (ok : Checked C use k start B D f A S) :
    Checked (menus R (byMask C) m) use k start B D f A S :=
  good.checked (pair_score ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
