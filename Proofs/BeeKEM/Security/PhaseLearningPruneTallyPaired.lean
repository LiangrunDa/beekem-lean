module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyOptimal
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {U : Nat → Type*} [∀ z, Fintype (U z)]
    {q : Nat → Nat} {p : ∀ z, Nat → Bool → U z → Bool}

def Paired (q : Nat → Nat) (p : ∀ z, Nat → Bool → U z → Bool) : Prop :=
  ∃ σ : ∀ z, Nat → Equiv.Perm (U z), ∀ d : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k : Nat,
    1 ≤ k → k ≤ q z+2 →
    z^d * unmatched (p z k true) (p z k false) (σ z k) ≤ Fintype.card (U z)

theorem paired_iff : Paired q p ↔ FiniteBalance q p := by
  constructor
  · rintro ⟨σ,good⟩ d
    obtain ⟨l,le⟩ := good d
    exact ⟨l,fun z hz k hk up ↦ (Nat.mul_le_mul_left _
      (least (p z k true) (p z k false) (σ z k))).trans (le z hz k hk up)⟩
  intro good
  choose σ matchSize using fun z k ↦ optimum (p z k true) (p z k false)
  refine ⟨σ,fun d ↦ ?_⟩
  obtain ⟨l,le⟩ := good d
  refine ⟨l,fun z hz k hk up ↦ ?_⟩
  rw [matchSize]
  exact le z hz k hk up

theorem of_pairs (σ : ∀ z, Nat → Equiv.Perm (U z)) (E : ∀ z, Nat → Finset (U z))
    (rare : ∀ d : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k : Nat, 1 ≤ k → k ≤ q z+2 →
      z^d * (E z k).card ≤ Fintype.card (U z))
    (pair : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i, i ∉ E z k →
      p z k true i = p z k false (σ z k i)) : FiniteBalance q p := by
  apply paired_iff.mp
  refine ⟨σ,fun d ↦ ?_⟩
  obtain ⟨l,le⟩ := rare d
  refine ⟨l,fun z hz k hk up ↦ ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) (le z hz k hk up)
  intro a ia
  by_contra free
  have bad := (Finset.mem_filter.mp ia).2
  simp only [pair z k hk up a free,bne_self_eq_false,Bool.false_eq_true] at bad

theorem of_exact (σ : ∀ z, Nat → Equiv.Perm (U z))
    (pair : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i, p z k true i = p z k false (σ z k i)) :
    FiniteBalance q p :=
  of_pairs σ (fun _ _ ↦ ∅) (fun _ ↦ ⟨0,fun _ _ _ _ _ ↦ by simp⟩)
    (fun z k lo up i _ ↦ pair z k lo up i)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
