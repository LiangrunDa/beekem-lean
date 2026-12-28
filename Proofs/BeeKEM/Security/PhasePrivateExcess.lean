module

public import Proofs.BeeKEM.Security.PhasePrivateReliable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

open Residual (magnitude)
open Prune.Sampling

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_score (ki : UniformSmall (rawKI S hh A q)) (rel : RawReliable S hh A q) :
    UniformSmall (rawExcess S hh A q) := by
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  refine (ki.add risk).mono fun z k hk ↦ ?_
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) false
  have result := Game.guarantee (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor A q z) (bad := rawBad S hh A q z k) meas le_rfl (joint z k hk)
  exact result.score.trans (add_le_add ENNReal.half_le_self le_rfl)

theorem flex_score (ki : UniformSmall (flexKI S hh T)) (rel : FlexReliable S hh T) :
    UniformSmall (flexExcess S hh T) := by
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  refine (ki.add risk).mono fun z k hk ↦ ?_
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged Derived.tags
  have meas := measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) false
  have result := Game.guarantee (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor T z) (bad := flexBad S hh T z k) meas le_rfl (joint z k hk)
  exact result.score.trans (add_le_add ENNReal.half_le_self le_rfl)

end Proofs.BeeKEM.Security.Live.Phase.Private
