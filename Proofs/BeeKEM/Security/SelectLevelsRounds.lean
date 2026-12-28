module

public import Proofs.BeeKEM.Security.SelectLevelsTrapped

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

noncomputable def rounds (C : Criterion m q h) (X : Finset (Address m q h)) :
    Nat → Finset (Address m q h)
  | 0 => X
  | n+1 => peel C (rounds C X n)

variable {X Y : Finset (Address m q h)} {n : Nat}

theorem rounds_mono (le : X ⊆ Y) (C : Criterion m q h) :
    rounds C X n ⊆ rounds C Y n := by
  induction n with
  | zero => exact le
  | succ _ ih => exact peel_mono C ih

theorem decreasing (C : Criterion m q h) (n : Nat) :
    rounds C Finset.univ (n+1) ⊆ rounds C Finset.univ n := by
  induction n with
  | zero => exact Finset.subset_univ _
  | succ _ ih => exact peel_mono C ih

theorem settles (lt : rank a < n) :
    a ∈ rounds C X n ↔ a ∈ missing C.greedy := by
  induction n generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [rounds,← fixed_missing C,mem_peel,mem_peel]
    have eq : trapped (rounds C X n) a = trapped (missing C.greedy) a :=
      funext fun _ ↦ propext <| trapped.congr fun b early ↦
        ih (early.trans_le (Nat.le_of_lt_succ lt))
    rw [eq]

theorem settles_all (C : Criterion m q h) (X : Finset (Address m q h)) :
    rounds C X (q+2) = missing C.greedy := by
  ext a
  apply settles
  rcases a with _|_|⟨j,_⟩
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  exact Nat.succ_lt_succ j.isLt

theorem unique_fixed (stable : peel C X = X) : X = missing C.greedy := by
  have all (n : Nat) : rounds C X n = X := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rounds,ih,stable]
  exact (all _).symm.trans (settles_all C X)

theorem root_rounds (hh : 0 < h) (i : Slot q) (C : Criterion m q h)
    (X : Finset (Address m q h)) :
    root hh i ∉ rounds C X (i.val+2) ↔ h ≤ C.greedy.keep i := by
  exact (not_congr (settles (X := X) (C := C) (a := root hh i)
    (n := i.val+2) (Nat.lt_succ_self _))).trans
      ((not_congr missing_iff).trans (not_not.trans (root_mark hh)))

end Links

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
