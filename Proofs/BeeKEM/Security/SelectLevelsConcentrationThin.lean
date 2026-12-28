module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationSingle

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

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}

def Thin (W : Law m) (d : Target.Selectors m q) (a b z : Nat)
    (e : Nat → Transcript (User (m z)) → Prop) :=
  (∀ k t, e k t → eligible d z k t) ∧
  (∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ 1 < (z : ℝ≥0∞)^a * (W z k).value (e k)) ∧
  ∀ k i, (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ e k t ∧ serves d z k i t) ≤ 1

theorem thin_of_failure {z k a b : Nat} (pos : 1 ≤ k) (le : k ≤ q z+2)
    (no : ¬ Frequent (W z k) (eligible d z k) (serves d z k) (z^a) (z^b)) :
    ∃ e, Thin W d a b z e := by
  unfold Frequent at no
  push Not at no
  obtain ⟨r,sub,large,small⟩ := no
  rw [Nat.cast_pow] at large
  let e := fun (j : Nat) (t : Transcript (User (m z))) ↦ j = k ∧ r t
  refine ⟨e,?_,⟨k,pos,le,?_⟩,?_⟩
  · rintro j t ⟨rfl,yes⟩
    exact sub t yes
  · simpa only [e,true_and] using large
  intro j i
  by_cases eq : j = k
  · subst j
    rw [← Nat.cast_pow]
    exact (mul_le_mul_right ((W z k).mono fun t h ↦ ⟨h.1.2,h.2⟩) _).trans (small i)
  simp [e,eq,(W z j).empty]

theorem thin_sequence (no : ¬ Local W d) :
    ∃ (a : Nat) (Z : Nat → Nat), ∀ b, b+1 ≤ Z b ∧ ∃ e, Thin W d a b (Z b) e := by
  unfold Local at no
  push Not at no
  obtain ⟨a,fail⟩ := no
  have yes (b : Nat) : ∃ z, b+1 ≤ z ∧ ∃ e, Thin W d a b z e := by
    obtain ⟨z,start,k,pos,le,bad⟩ := fail b (b+1)
    exact ⟨z,start,thin_of_failure pos le bad⟩
  exact ⟨a,Classical.skolem.mp yes⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
