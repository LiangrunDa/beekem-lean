import Scratch.BeeKEMPPT.TickPolicies

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open Batch.Path (diff)
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_all (sec : RawAll hh S m q) :
    Together (raw S hh m q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (together_iff _ (fun _ ↦ ⟨fun _ ↦ .stop false, fun _ ↦ trivial⟩)).mpr
  intro A
  rw [← raw_same S hh A]
  exact (sec (PolyBound.const 0) _ (cheap A)).1

theorem flex_all (sec : FlexAll hh S m q) :
    Together (flex S hh m q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (together_iff _ (fun _ ↦ ⟨fun _ _ ↦ .stop false, fun _ _ ↦ trivial⟩)).mpr
  intro T
  rw [← flex_same S hh T]
  exact (sec (PolyBound.const 0) _ (fast T)).1

/-- The same bound applies to the means of all private tape mixtures, with no
    cost or tape length restriction. -/
theorem raw_bound_all (sec : Together (raw S hh m q)) :
    ∃ ε, Negligible ε ∧ ∀ {σ : ℕ → Type} {r : ℕ → ℕ} (A : Phase.Private.Original P bits m σ r),
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,ne,le⟩ := sec
  refine ⟨ε,ne,?_⟩
  intro σ r A z k hk
  rw [raw_eq,Residual.magnitude,totalRaw,Phase.Randomize.avg]
  apply avg_bound (positive r z)
  intro i
  exact le z k hk ⟨rawPlayer q A i.val z, (fix A i.val z).queryBound _⟩

theorem flex_bound_all (sec : Together (flex S hh m q)) :
    ∃ ε, Negligible ε ∧ ∀ {σ : ℕ → Type} {r : ℕ → ℕ} (T : Tagged P bits m q σ r),
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε,ne,le⟩ := sec
  refine ⟨ε,ne,?_⟩
  intro σ r T z k hk
  rw [flex_eq,Residual.magnitude,totalFlex,Phase.Randomize.avg]
  apply avg_bound (positive r z)
  intro i
  exact le z k hk ⟨flexPlayer T i.val z, Actor.select_queries (fix T i.val z)⟩

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)

include pm pq room small

theorem raw_iff : RawAll hh S m q ↔ Together (raw S hh m q) := by
  refine ⟨raw_all S hh,fun sec ↦ ?_⟩
  obtain ⟨ε,ne,le⟩ := raw_bound_all S hh sec
  intro _ _ _ A _
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.raw S hh A pm pq room small
  have ki : UniformSmall (rawKI S hh A q) := ⟨ε,ne,le A⟩
  exact ⟨ki,rel,Phase.Private.raw_score S hh A ki rel⟩

theorem flex_iff : FlexAll hh S m q ↔ Together (flex S hh m q) := by
  refine ⟨flex_all S hh,fun sec ↦ ?_⟩
  obtain ⟨ε,ne,le⟩ := flex_bound_all S hh sec
  intro _ _ _ T _
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.flex S hh T pm pq room small
  have ki : UniformSmall (flexKI S hh T) := ⟨ε,ne,le T⟩
  exact ⟨ki,rel,Phase.Private.flex_score S hh T ki rel⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree
