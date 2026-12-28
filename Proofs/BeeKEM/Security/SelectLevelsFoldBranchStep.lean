module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudAll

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

namespace Branch

abbrev Event (m : Nat) := Transcript (User m) → Prop
abbrev Request (m q : Nat) := Slot q → Event m
abbrev ArrayAt (m q : Nat) := Slot q → Table m q
abbrev Axis (m q : Nat) := Slot q × User m × Slot q

def literal (k : Nat) (a : Axis m q) (t : Transcript (User m)) : Bool → Prop
  | true => last a.1 t a.2.1 = a.2.2.val+1
  | false => due k a.1 t a.2.1 a.2.2 = true

def child (g : Request m q) (k : Nat) (p : Event m) (a : Axis m q) (v : Bool) : Event m :=
  fun t ↦ p t ∧ g a.1 t ∧ literal k a t v

def covers (g : Request m q) (k R : Nat) (M : ArrayAt m q) (t : Transcript (User m)) :=
  ∀ i, g i t → (defects (M i) k i t).card ≤ R

/-- At each node one slot is fixed before the exceptional identities are removed. -/
def Fork (g : Request m q) (k R : Nat) (live : Event m → Prop) : Nat → Event m → Prop
  | 0, p => live p
  | d+1, p => ∃ i : Slot q, ∀ s : Finset (User m), s.card ≤ R →
      ∃ x ∉ s, ∃ j : Slot q, ∀ v : Bool, Fork g k R live d (child g k p (i,x,j) v)

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

theorem wrong (bad : x ∈ defects (M i) k i t) :
    ∃ j : Slot q, literal k (i,x,j) t (!(M i x j)) := by
  by_contra! no
  apply (sound_at.mpr ?_) bad
  constructor
  · intro j yes
    cases eq : M i x j
    · have h := no j
      rw [eq] at h
      exact (h yes).elim
    rfl
  intro j yes
  cases eq : M i x j
  · rfl
  have h := no j
  rw [eq] at h
  exact (h yes).elim

theorem reduce (stop : ¬ Fork g k R live (d+1) p) :
    ∃ M : ArrayAt m q, ∀ t, p t → covers g k R M t ∨
      ∃ a : Axis m q, let r := child g k p a (!(M a.1 a.2.1 a.2.2))
        ¬ Fork g k R live d r ∧ r t := by
  classical
  rw [Fork] at stop
  push Not at stop
  let M : ArrayAt m q := fun i x j ↦ decide (Fork g k R live d (child g k p (i,x,j) true))
  refine ⟨M,fun t yes ↦ or_iff_not_imp_left.mpr ?_⟩
  intro bad
  rw [covers] at bad
  push Not at bad
  obtain ⟨i,hit,many⟩ := bad
  obtain ⟨s,few,one⟩ := stop i
  obtain ⟨x,miss,apart⟩ := Finset.not_subset.mp (fun sub ↦ many.not_ge ((card_le_card sub).trans few))
  obtain ⟨j,l⟩ := wrong miss
  refine ⟨(i,x,j),?_,yes,hit,l⟩
  obtain ⟨v,no⟩ := one x apart j
  by_cases high : Fork g k R live d (child g k p (i,x,j) true)
  · have eq : M i x j = true := decide_eq_true high
    change ¬ Fork g k R live d (child g k p (i,x,j) (!(M i x j)))
    rw [eq]
    cases v
    · exact no
    exact (no high).elim
  have eq : M i x j = false := decide_eq_false high
  change ¬ Fork g k R live d (child g k p (i,x,j) (!(M i x j)))
  rw [eq]
  exact high

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
