module

public import Proofs.BeeKEM.Security.PhasePrivateGuard
public import Proofs.BeeKEM.Security.LiveMonitorIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (F : Policies P bits m τ)
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

noncomputable def rawEarly (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (Live.Monitor.exception (rawGame S hh m q r z) (rawActor A q z)
    (fun b ↦ rawActor (rawGuard F A q b) q z) k)

noncomputable def rawContinuation (q : Nat → Nat) : Amount :=
  fun z k ↦ Live.Monitor.residual (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) (fun b ↦ rawActor (rawGuard F A q b) q z) k

theorem raw_early (rare : UniformSmall (rawEarly F S hh A q))
    (secure : ∀ b, UniformSmall (rawKI S hh (rawGuard F A q b) q)) :
    UniformSmall (rawKI S hh A q) := by
  refine (((secure false).add (secure true)).add rare).mono fun z k _ ↦ ?_
  exact (Live.Monitor.sandwich _ _ _ k (rawStops F A S hh q z k)
    (rawKeeps F A S hh q z k)).bound (distribution S m q h r z)

noncomputable def flexEarly (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (Live.Monitor.exception (flexGame S hh m q r z) (flexActor T z)
    (fun b ↦ flexActor (flexGuard F T b) z) k)

noncomputable def flexContinuation : Amount :=
  fun z k ↦ Live.Monitor.residual (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) (fun b ↦ flexActor (flexGuard F T b) z) k

theorem flex_early (rare : UniformSmall (flexEarly F S hh T))
    (secure : ∀ b, UniformSmall (flexKI S hh (flexGuard F T b))) :
    UniformSmall (flexKI S hh T) := by
  refine (((secure false).add (secure true)).add rare).mono fun z k _ ↦ ?_
  exact (Live.Monitor.sandwich _ _ _ k (flexStops F T S hh z k)
    (flexKeeps F T S hh z k)).bound (distribution S m q h r z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_continuation
    (secure : UniformSmall (rawKI S hh (rawGuard F A q false) q)) :
    UniformSmall (rawKI S hh A q) ↔
      UniformSmall (magnitude (rawContinuation F S hh A q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let L : Amount := fun z k ↦ Live.Monitor.signed (rawGame S hh m q r z)
    (distribution S m q h r z) (rawActor A q z) k
  suffices cmp : Close L (rawContinuation F S hh A q) from cmp.iff_small
  refine secure.mono fun z k _ ↦ ?_
  let D := (protocol S hh m q z).controller.source
  have obs := measurable D.game (rawGuard F A q false) z
    (fun a ↦ a.player (q z+1)) k (fun _ _ ↦ D.measurable_accept _ _ _ _)
  have eq := (rawStops F A S hh q z k).partition (distribution S m q h r z) obs
  exact (congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) eq).le

theorem flex_continuation
    (secure : UniformSmall (flexKI S hh (flexGuard F T false))) :
    UniformSmall (flexKI S hh T) ↔
      UniformSmall (magnitude (flexContinuation F S hh T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let L : Amount := fun z k ↦ Live.Monitor.signed (flexGame S hh m q r z)
    (distribution S m q h r z) (flexActor T z) k
  suffices cmp : Close L (flexContinuation F S hh T) from cmp.iff_small
  refine secure.mono fun z k _ ↦ ?_
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have obs := measurable D.game (flexGuard F T false) z
    (fun a ↦ Tag.compile (Actor.select a)) k (fun _ _ ↦ D.measurable_accept _ _ _ _)
  have eq := (flexStops F T S hh z k).partition (distribution S m q h r z) obs
  exact (congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) eq).le

end Proofs.BeeKEM.Security.Live.Phase.Private
