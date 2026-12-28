module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

def fits (Y W B : Finset Nat) := W ⊆ Y ∧ Disjoint Y B

instance (Y W B : Finset Nat) : Decidable (fits Y W B) := by
  unfold fits
  infer_instance

def errors (Y V D : User m → Finset Nat) := univ.filter fun b ↦ ¬fits (Y b) (V b) (D b)

theorem mem_errors : b ∈ errors Y V D ↔ ¬fits (Y b) (V b) (D b) := by
  simp only [errors,mem_filter,mem_univ,true_and]

def restrictTo (E : Finset (User m)) (V : User m → Finset Nat) (b : User m) :=
  if b ∈ E then V b else ∅

def extend (q : Nat) (E : Finset (User m)) (D : User m → Finset Nat) (b : User m) :=
  if b ∈ E then insert (q+2) (D b) else ∅

def bill (q : Nat) (Y V D : User m → Finset Nat) :=
  cost (restrictTo (errors Y V D) V) (extend q (errors Y V D) D)

abbrev Script (m q R : Nat) := Fin R → Option (Atom m q)

def unpack (C : Script m q R) : Word m q R := fun j ↦ (C j).getD (Atom.blank m q)

def enabled (C : Script m q R) (b : User m) := ∃ j, (C j).isSome = true ∧ (unpack C j).1 = b

instance (C : Script m q R) (b : User m) : Decidable (enabled C b) := by
  unfold enabled
  infer_instance

def Correct (C : Script m q R) (Y V D : User m → Finset Nat) :=
  ∀ b, if enabled C b then
    (∀ r ∈ V b, ¬denies (unpack C) b r) ∧ ∀ r ∈ D b, denies (unpack C) b r
  else fits (Y b) (V b) (D b)

variable {C : Script m q R}

theorem enabled_of (yes : Correct C Y V D) (bad : b ∈ errors Y V D) : enabled C b := by
  by_contra off
  exact mem_errors.mp bad (by simpa only [ite_eq_right off] using yes b)

theorem extend_hit (on : enabled C b) : denies (unpack C) b (q+2) := by
  obtain ⟨j,_,eq⟩ := on
  refine ⟨j,eq,?_⟩
  rw [Atom.blocks,ite_eq_right (Nat.succ_ne_zero _)]
  exact .inl (unpack C j).2.2.1.isLt

theorem lower (yes : Correct C Y V D) : bill q Y V D ≤ R := by
  apply RunBook.lower (C := unpack C)
  constructor
  · intro b r mem
    simp only [restrictTo] at mem
    split at mem
    · rename_i bad
      have ok := yes b
      rw [ite_eq_left (enabled_of yes bad)] at ok
      exact ok.1 r mem
    exact (notMem_empty _ mem).elim
  intro b r mem
  unfold extend at mem
  split at mem
  · rename_i bad
    have on := enabled_of yes bad
    have ok := yes b
    rw [ite_eq_left on] at ok
    rcases mem_insert.mp mem with rfl|old
    · exact extend_hit on
    exact ok.2 r old
  exact (notMem_empty _ mem).elim

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
