module

public import Proofs.BeeKEM.Security.PhasePrivateBinarySigned
public import Proofs.BeeKEM.Security.PhasePrivateBinaryZero
public import Proofs.BeeKEM.Security.PhasePrivateBinaryBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

theorem lower_congr {a b : Amount} (same : Residual.Close a b) (slack : Amount) :
    Lower (fun z k ↦ a z k + slack z k) ↔ Lower (fun z k ↦ b z k + slack z k) := by
  have eq : Residual.Close (fun z k ↦ a z k + slack z k) (fun z k ↦ b z k + slack z k) := by
    simpa only [Residual.Close,add_sub_add_right_eq_sub] using same
  exact ⟨eq.symm.lower,eq.lower⟩
variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable def rawRefused (q : Nat → Nat) : Amount := fun z k ↦
  1-(rawGame S hh m q r z).safeProb (distribution S m q h r z) (rawActor A q z) k true

theorem raw_necessary (small : UniformSmall (rawExcess S hh A q)) :
    Lower (fun z k ↦ totalRaw m q h hh S (original q false A) z k + rawRefused S hh A q z k) := by
  refine (small.add small).mono fun z k _ ↦ ?_
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  rw [deficit,raw_gap]
  exact Game.adjusted_necessary (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor A q z) meas

theorem raw_adjusted (rel : RawReliable S hh A q) :
    UniformSmall (rawExcess S hh A q) ↔
      Lower (fun z k ↦ totalRaw m q h hh S (original q false A) z k + rawRefused S hh A q z k) := by
  refine ⟨raw_necessary S hh A,fun lower ↦ ?_⟩
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  unfold Lower at lower
  refine (lower.add risk).mono fun z k hk ↦ ?_
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  have result := Game.adjusted_bound (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor A q z) (bad := rawBad S hh A q z k) meas (joint z k hk)
  rw [deficit,raw_gap]
  exact result.trans (add_le_add ENNReal.half_le_self le_rfl)

noncomputable def flexRefused : Amount := fun z k ↦
  1-(flexGame S hh m q r z).safeProb (distribution S m q h r z) (flexActor T z) k true

theorem flex_necessary (small : UniformSmall (flexExcess S hh T)) :
    Lower (fun z k ↦ totalFlex hh S (tagged false T) z k + flexRefused S hh T z k) := by
  refine (small.add small).mono fun z k _ ↦ ?_
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have meas := measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  rw [deficit,flex_gap]
  exact Game.adjusted_necessary (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor T z) meas

theorem flex_adjusted (rel : FlexReliable S hh T) :
    UniformSmall (flexExcess S hh T) ↔
      Lower (fun z k ↦ totalFlex hh S (tagged false T) z k + flexRefused S hh T z k) := by
  refine ⟨flex_necessary S hh T,fun lower ↦ ?_⟩
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  unfold Lower at lower
  refine (lower.add risk).mono fun z k hk ↦ ?_
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have meas := measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  have result := Game.adjusted_bound (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor T z) (bad := flexBad S hh T z k) meas (joint z k hk)
  rw [deficit,flex_gap]
  exact result.trans (add_le_add ENNReal.half_le_self le_rfl)

variable (H : Book m q L W) {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include room ok pm pq ph pr pu pL fast

theorem raw_residual (params : RawInputs H hh S (fun _ ↦ original q false A) unit)
    (active : RawFast q A) (rel : RawReliable S hh A q) :
    UniformSmall (rawExcess S hh A q) ↔
      Lower (fun z k ↦ H.residual hh S (fun _ ↦ Data.unchanged) r
        (fun _ j z _ ↦ rawPlayer q (original q false A) j z) z k + rawRefused S hh A q z k) := by
  have same := raw_close H hh S _ room ok pm pq ph pr pu pL fast params
    (Book.raw_constant _ (original_fast false active))
  exact (raw_adjusted S hh A rel).trans (lower_congr same _)

theorem flex_residual (params : FlexInputs H hh S (fun _ ↦ tagged false T) unit)
    (active : FlexFast T) (rel : FlexReliable S hh T) :
    UniformSmall (flexExcess S hh T) ↔
      Lower (fun z k ↦ H.residual hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (fun _ ↦ flexPlayer (tagged false T)) z k + flexRefused S hh T z k) := by
  have same := flex_close H hh S _ room ok pm pq ph pr pu pL fast params
    (Book.flex_constant _ (tagged_fast false active))
  exact (flex_adjusted S hh T rel).trans (lower_congr same _)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero
