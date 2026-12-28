module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

variable {F : Spot.Score m} {p : Nat → PublicEvent m} {U : Nat → Nat}

def Joint (q : Nat → Nat) (F : Spot.Score m) (p : Nat → PublicEvent m) (U : Nat → Nat) :=
  ∃ l, ∀ z ≥ l, ∀ i ≤ U z, OnBudget F (p i) q (U z) z

theorem simultaneous (ok : ∀ i, Balanced q F (p i)) (a b : Nat) :
    ∃ l, ∀ z ≥ l, ∀ i ≤ b, OnBudget F (p i) q a z := by
  induction b with
  | zero =>
    obtain ⟨l,good⟩ := (ok 0).uniform a
    exact ⟨l,fun z late i le ↦ (Nat.eq_zero_of_le_zero le).symm ▸ good z late⟩
  | succ b ih =>
    obtain ⟨l,good⟩ := ih
    obtain ⟨r,last⟩ := (ok (b+1)).uniform a
    refine ⟨max l r,fun z hz i le ↦ ?_⟩
    rcases le.eq_or_lt with eq|lt
    · rw [eq]
      exact last z (max_le_iff.mp hz).2
    exact good z (max_le_iff.mp hz).1 i (Nat.le_of_lt_succ lt)

theorem diagonal (ok : ∀ i, Balanced q F (p i)) :
    ∃ U, Growing U ∧ Joint q F p U := by
  classical
  choose start good using fun a ↦ simultaneous ok a a
  let U := fun z ↦ Nat.findGreatest (fun n ↦ start n ≤ z) z
  have up : Monotone U := fun _ _ le ↦ Nat.findGreatest_mono (fun _ h ↦ h.trans le) le
  have rise (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ U z := by
    refine ⟨max n (start n),fun z hz ↦ ?_⟩
    exact Nat.le_findGreatest (max_le_iff.mp hz).1 (max_le_iff.mp hz).2
  refine ⟨U,⟨up,fun z ↦ Nat.findGreatest_le z,rise⟩,start 0,fun z hz ↦ good (U z) z ?_⟩
  exact Nat.findGreatest_spec (P := fun n ↦ start n ≤ z) (Nat.zero_le z) hz

theorem Joint.select (joint : Joint q F p U) (rise : Growing U)
    (j : Nat → Nat → Nat) (cap : ∀ z k, 1 ≤ k → k ≤ q z+2 → j z k ≤ U z) :
    Balanced q F (fun z k ↦ p (j z k) z k) := by
  obtain ⟨l,ok⟩ := joint
  apply balanced_of_uniform
  intro a
  obtain ⟨r,hi⟩ := rise.2.2 a
  refine ⟨max l (max r 1),fun z hz k pos bound u fit ↦ ?_⟩
  obtain ⟨late,s⟩ := max_le_iff.mp hz
  obtain ⟨big,one⟩ := max_le_iff.mp s
  exact (ok z late (j z k) (cap z k pos bound)).mono one (hi z big) k pos bound u fit

theorem balanced_iff_joint : (∀ i, Balanced q F (p i)) ↔ ∃ U, Growing U ∧ Joint q F p U := by
  refine ⟨diagonal,?_⟩
  rintro ⟨U,rise,⟨l,ok⟩⟩ i
  apply balanced_of_uniform
  intro a
  obtain ⟨r,hi⟩ := rise.2.2 (max i a)
  refine ⟨max l (max r 1),fun z hz ↦ ?_⟩
  obtain ⟨late,s⟩ := max_le_iff.mp hz
  obtain ⟨big,one⟩ := max_le_iff.mp s
  exact (ok z late i (max_le_iff.mp (hi z big)).1).mono one (max_le_iff.mp (hi z big)).2

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
