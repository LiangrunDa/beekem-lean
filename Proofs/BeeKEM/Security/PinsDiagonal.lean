module

public import Proofs.BeeKEM.Security.LotteryClear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open Cover (mask)

variable {g : DAG} {qs : List (Query (User m))} {i : Slot q}
    {C : Mask m q} {r : CoveringArray.Row (Coord m q)}

def Valid (g : DAG) (qs : List (Query (User m))) (k : Nat) (C : Mask m q) : Prop :=
  C.Rostered g qs ∧ C.OutsideWallet qs k

theorem combine (T : Coord m q → Mask m q) (ok : ∀ c, Valid g qs k (T c))
    (diag : ∀ c, value (T c) c = value C c) (sub : ∀ c, Neighborhood.Sub (T c) C) :
    Valid g qs k C := by
  have rows : ∀ j, C.row j = true → (T (.inr j)).row j = true :=
    fun j mark ↦ (diag (.inr j)).trans mark
  constructor
  · intro j mark
    obtain ⟨leaves,links⟩ := (ok (.inr j)).1 j (rows j mark)
    exact ⟨fun b need ↦ (sub _).1 b (leaves b need), fun u dep ↦ (sub _).2 u (links u dep)⟩
  · intro x s leak
    exact ⟨fun mark ↦ ((ok (.inl x)).2 x s leak).1 ((diag (.inl x)).trans mark),
      fun j mark ↦ ((ok (.inr j)).2 x s leak).2 j (rows j mark)⟩

theorem local_value {u v : CoveringArray.Row (Coord m q)} {c : Coord m q} (eq : u c = v c) :
    value (mask i u) c = value (mask i v) c := by
  cases c with
  | inl b => exact eq
  | inr j =>
    change (mask i u).row j = (mask i v).row j
    simp only [mask, eq]

theorem fixed (g : DAG) (qs : List (Query (User m))) (i : Slot q) :
    mask i (value (rosterLeast g qs i)) = rosterLeast g qs i := by
  have rows : (mask i (value (rosterLeast g qs i))).row = (rosterLeast g qs i).row := by
    funext j
    rcases lt_trichotomy j i with lt | same | gt
    · simp [mask, lt, lt.ne, value]
    · subst j
      simp [mask, rosterLeast_active]
    · have no : (rosterLeast g qs i).row j = false := Bool.eq_false_iff.mpr fun h ↦
        gt.not_ge (rosterLeast_row.mp h).depends.le
      simp [mask, gt.ne', gt.not_gt, no]
  exact congrArg₂ Mask.mk rfl rows

def one (i : Slot q) (C : Mask m q) (r : CoveringArray.Row (Coord m q)) (c : Coord m q) : Mask m q :=
  mask i (Function.update (value C) c (r c))

theorem joint (ok : ∀ c, Valid g qs k (one i (rosterLeast g qs i) r c)) :
    Valid g qs k (mask i r) := by
  let R := rosterLeast g qs i
  let T := one i R r
  have diag : ∀ c, value (T c) c = value (mask i r) c :=
    fun c ↦ local_value (Function.update_self c (r c) (value R))
  have sub : ∀ a, value R a = true → value (mask i r) a = true := by
    intro a h
    have act : (T a).row i = true := by simp [T, one, mask]
    have low : Neighborhood.Sub R (T a) := rosterLeast_subset (ok a).1 act
    exact (diag a).symm.trans (low.atCoord a h)
  apply combine T ok diag
  intro c
  have all : ∀ a, value (T c) a = true → value (mask i r) a = true := by
    intro a h
    by_cases same : a = c
    · subst a
      exact (diag c).symm.trans h
    apply sub a
    have eq : value (T c) a = value (mask i (value R)) a :=
      local_value (Function.update_of_ne same _ _)
    rw [show mask i (value R) = R from fixed ..] at eq
    exact eq.symm.trans h
  exact ⟨fun b ↦ all (.inl b), fun j ↦ all (.inr j)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Pins
