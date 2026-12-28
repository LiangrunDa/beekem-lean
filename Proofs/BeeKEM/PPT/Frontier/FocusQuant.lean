module

public import Proofs.BeeKEM.PPT.Frontier.FocusRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

open Levels Levels.Family
open Residual (magnitude)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

noncomputable def halved (u : Nat → Nat → ℝ≥0∞) : Nat → Nat → ℝ≥0∞ :=
  fun z k ↦ u z k / 2

theorem halve {u v : Nat → Nat → ℝ≥0∞} (le : UpTo u v) :
    UpTo (halved u) (halved v) := by
  obtain ⟨e,small,bound⟩ := le
  refine ⟨e,small,fun z k hk ↦ ?_⟩
  unfold halved
  refine (ENNReal.div_le_div_right (bound z k hk) _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add le_rfl ENNReal.half_le_self

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {v : Nat → Nat → ℝ≥0∞}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

structure RawBound (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (v : Nat → Nat → ℝ≥0∞) : Prop where
  confidentiality : UpTo (rawKI S hh D q) v
  reliability : RawReliable S hh D q
  excess : UpTo (rawExcess S hh D q) (halved v)

structure FlexBound (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : Tagged P bits m q σ r)
    (v : Nat → Nat → ℝ≥0∞) : Prop where
  confidentiality : UpTo (flexKI S hh T) v
  reliability : FlexReliable S hh T
  excess : UpTo (flexExcess S hh T) (halved v)

theorem RawBound.secure (bound : RawBound hh S D q v) (tiny : UniformSmall v) :
    RawSecure hh S D q :=
  ⟨bound.confidentiality.small tiny,bound.reliability,
    bound.excess.small (tiny.mono fun _ _ _ ↦ ENNReal.half_le_self)⟩

theorem FlexBound.secure (bound : FlexBound hh S T v) (tiny : UniformSmall v) :
    FlexSecure hh S T :=
  ⟨bound.confidentiality.small tiny,bound.reliability,
    bound.excess.small (tiny.mono fun _ _ _ ↦ ENNReal.half_le_self)⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm pq ph room small

theorem raw_bound_of_ki (ki : UpTo (rawKI S (Varying.positive q) D q) v) :
    RawBound hh S D q v := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← raw_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)] at ki
  have reliable := raw_reliable S hh D pm pq ph room small
  refine ⟨ki,reliable, UpTo.trans ?_ (halve ki)⟩
  obtain ⟨ε,negl,joint⟩ := reliable
  refine ⟨fun z _ ↦ ε z,⟨ε,negl,fun _ _ _ ↦ le_rfl⟩,fun z k pos ↦ ?_⟩
  let g := (protocol S hh m q z).controller.source
  have meas := Phase.Private.measurable g.game D z (fun x ↦ x.player (q z+1)) k
    (fun _ _ ↦ g.measurable_accept _ _ _ _) false
  exact (Game.guarantee (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor D q z) (bad := rawBad S hh D q z k) meas le_rfl (joint z k pos)).score

theorem flex_bound_of_ki (ki : UpTo (flexKI S (Varying.positive q) T) v) :
    FlexBound hh S T v := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)] at ki
  have reliable := flex_reliable S hh T pm pq ph room small
  refine ⟨ki,reliable, UpTo.trans ?_ (halve ki)⟩
  obtain ⟨ε,negl,joint⟩ := reliable
  refine ⟨fun z _ ↦ ε z,⟨ε,negl,fun _ _ _ ↦ le_rfl⟩,fun z k pos ↦ ?_⟩
  let g := ((protocol S hh m q z).derived
    (Derived.transform (S.enc z) (S.decode z))).tagged Derived.tags
  have meas := Phase.Private.measurable g.game T z (fun x ↦ Tag.compile (Actor.select x)) k
    (fun _ _ ↦ g.measurable_accept _ _ _ _) false
  exact (Game.guarantee (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor T z) (bad := flexBad S hh T z k) meas le_rfl (joint z k pos)).score

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
