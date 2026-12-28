module

public import Proofs.BeeKEM.PPT.Frontier.PathRate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Family
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute
open Select.Meter (Actor)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped clipped_pos)
open HistoryClient

namespace Paths

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {z : Nat}

def TaggedBalance (fill : ∀ z, (P z).SK) (T : Tagged P bits m q σ r) (z : Nat) : Prop :=
  ∀ ids y, Balanced (fill z) (fun i : Fin (Phase.Private.count r z) ↦ flexPlayer T i.val z ids y)

def PlainBalance (fill : ∀ z, (P z).SK) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (z : Nat) : Prop :=
  ∀ y, Balanced (fill z) (fun i : Fin (Phase.Private.count r z) ↦ rawPlayer q D i.val z y)

theorem tagged_of_stable {fill : ∀ z, (P z).SK} (stable : Secret.FlexStable fill T) (z : Nat) :
    TaggedBalance fill T z := by
  intro ids y
  have eq := permutes_of_stable (fun i ↦ ((T z i).value ids).value) y
    (fun i ↦ stable z i ids)
  simpa only [flexPlayer,Actor.tagged,Actor.select,Phase.Private.fix_eq] using eq.balanced

theorem plain_of_stable {fill : ∀ z, (P z).SK} (stable : Secret.RawStable fill q D) (z : Nat) :
    PlainBalance fill D q z := by
  intro y
  have eq := permutes_of_stable (fun i ↦ (D z i).value) y (stable z)
  simpa only [rawPlayer,Actor.originals,Phase.Private.fix_eq] using eq.balanced

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_value (ok : TaggedBalance S.fill T z) (k a : Nat) (pos : 1 ≤ k) :
    Secret.flexValue (Varying.positive q) S S.fill T z k a =
      totalFlex (Varying.positive q) S T z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact tagged_rate (Varying.positive q z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun i : Fin (Phase.Private.count r z) ↦ flexPlayer T i.val z) pos a ok

theorem raw_value (ok : PlainBalance S.fill D q z) (k a : Nat) (pos : 1 ≤ k) :
    Secret.rawValue (Varying.positive q) S S.fill D q z k a =
      totalRaw m q (Varying.height q) (Varying.positive q) S D z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact original_rate (Varying.positive q z) (S.K z) (S.e z) (S.S z) (q z)
    (fun i : Fin (Phase.Private.count r z) ↦ rawPlayer q D i.val z) pos a ok

open scoped ENNReal

theorem flex_zero (ok : ∀ᶠ z in Filter.atTop, TaggedBalance S.fill T z) :
    UniformSmall (Residual.magnitude (flexSteps S T)) := by
  obtain ⟨n,large⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨n,fun z hz k pos ↦ ?_⟩
  have eq := flex_value (large z hz) _ 0 (clipped_pos q z pos)
  simp only [Residual.magnitude,flex_sum,eq,← EndClient.flex_clip,sub_self,abs_zero,
    ENNReal.ofReal_zero,mul_zero,zero_le_one]

theorem raw_zero (ok : ∀ᶠ z in Filter.atTop, PlainBalance S.fill D q z) :
    UniformSmall (Residual.magnitude (rawSteps S D q)) := by
  obtain ⟨n,large⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨n,fun z hz k pos ↦ ?_⟩
  have eq := raw_value (large z hz) _ 0 (clipped_pos q z pos)
  simp only [Residual.magnitude,raw_sum,eq,← EndClient.raw_clip,sub_self,abs_zero,
    ENNReal.ofReal_zero,mul_zero,zero_le_one]

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
