module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryScore
public import Proofs.BeeKEM.Security.PhasePrivateBinaryGap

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

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem raw_run (z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := rawGame S hh m q r z
    G.run (rawActor (original q false A) q z) k w x =
      answer false (G.run (rawActor A q z) k w x) := by
  simp only [rawGame,rawActor,run,read_raw,run_vote]

theorem flex_run (z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := flexGame S hh m q r z
    G.run (flexActor (tagged false T) z) k w x =
      answer false (G.run (flexActor T z) k w x) := by
  simp only [flexGame,flexActor,run,Source.compiled_run,read_flex,run_vote]

theorem accept {U : Type} (k : Nat) (t : Transcript U) :
    Game.Accept k true (answer false t) ↔ Game.Accept k false t := by
  simp [Game.Accept,answer]

theorem signed {U Ω Y R : Type} [MeasurableSpace Ω] (G : Game U Ω Y R)
    (μ : Measure Ω) (A B : Game.Player U R) (k : Nat)
    (eq : ∀ x w, G.run B k w x = answer false (G.run A k w x)) :
    score G μ B k = G.falseGap μ A k := by
  have each (w : Nat → Bool) : G.outputProb μ B k true w = G.outputProb μ A k false w :=
    congrArg μ.real (Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq,eq,accept])
  simp only [score,diff,Game.falseGap,each]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_gap (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S (original q false A) z k =
      (rawGame S hh m q r z).falseGap (distribution S m q h r z) (rawActor A q z) k := by
  rw [← Binary.raw_score]
  exact signed _ _ _ _ _ (raw_run S hh A z k)

theorem flex_gap (z k : Nat) :
    totalFlex hh S (tagged false T) z k =
      (flexGame S hh m q r z).falseGap (distribution S m q h r z) (flexActor T z) k := by
  rw [← Binary.flex_score]
  exact signed _ _ _ _ _ (flex_run S hh T z k)

theorem raw_up (rel : RawReliable S hh A q) :
    UpTo (rawExcess S hh A q) (deficit (totalRaw m q h hh S (original q false A))) := by
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  refine ⟨_,risk,fun z k hk ↦ ?_⟩
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  have result := Game.false_bound (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor A q z) (bad := rawBad S hh A q z k) meas (joint z k hk)
  rw [deficit,raw_gap]
  exact result.trans (add_le_add ENNReal.half_le_self le_rfl)

theorem flex_up (rel : FlexReliable S hh T) :
    UpTo (flexExcess S hh T) (deficit (totalFlex hh S (tagged false T))) := by
  obtain ⟨δ,small,joint⟩ := rel
  have risk : UniformSmall (fun z _ ↦ δ z) := ⟨δ,small,fun _ _ _ ↦ le_rfl⟩
  refine ⟨_,risk,fun z k hk ↦ ?_⟩
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have meas := measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _) true
  have result := Game.false_bound (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor T z) (bad := flexBad S hh T z k) meas (joint z k hk)
  rw [deficit,flex_gap]
  exact result.trans (add_le_add ENNReal.half_le_self le_rfl)

theorem raw_excess (rel : RawReliable S hh A q)
    (lower : Lower (totalRaw m q h hh S (original q false A))) :
    UniformSmall (rawExcess S hh A q) := (raw_up S hh A rel).small lower

theorem flex_excess (rel : FlexReliable S hh T)
    (lower : Lower (totalFlex hh S (tagged false T))) :
    UniformSmall (flexExcess S hh T) := (flex_up S hh T rel).small lower

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero
