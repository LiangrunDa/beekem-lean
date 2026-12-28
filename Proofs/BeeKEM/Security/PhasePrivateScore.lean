module

public import Proofs.BeeKEM.Security.PhasePrivateGame
public import Proofs.BeeKEM.Security.PhasePrivatePrune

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

def protocol (m q : Nat → Nat) (z : Nat) :=
  generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)

def rawGame (m q r : Nat → Nat) (z : Nat) :=
  game (protocol S hh m q z).controller.source.game (r z)

def flexGame (m q r : Nat → Nat) (z : Nat) :=
  game (((protocol S hh m q z).derived
    (Derived.transform (S.enc z) (S.decode z))).tagged Derived.tags).game (r z)

def rawActor (q : Nat → Nat) (z : Nat) :=
  actor A z (fun a ↦ a.player (q z+1))

def flexActor (z : Nat) :=
  actor T z (fun a ↦ Tag.compile (Actor.select a))

theorem raw_bound (q : Nat → Nat) (z : Nat) : Game.QueryBound (rawActor A q z) (q z+1) :=
  queryBound A z _ _ fun a ↦ a.queryBound _

theorem flex_bound (z : Nat) : Game.QueryBound (flexActor T z) (q z+1) :=
  queryBound T z _ _ fun a ↦ Tag.compile_queries.mpr (Actor.select_queries a)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def distribution (m q h r : Nat → Nat) (z : Nat) :=
  (uniform (r z)).prod (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))

instance (m q h r : Nat → Nat) (z : Nat) : IsProbabilityMeasure (distribution S m q h r z) :=
  inferInstanceAs (IsProbabilityMeasure ((uniform (r z)).prod
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))))

noncomputable def rawKI (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((rawGame S hh m q r z).ki (distribution S m q h r z) (rawActor A q z) k)

noncomputable def flexKI (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((flexGame S hh m q r z).ki (distribution S m q h r z) (flexActor T z) k)

noncomputable def rawExcess (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((rawGame S hh m q r z).advantage
    (distribution S m q h r z) (rawActor A q z) k - 1/2)

noncomputable def flexExcess (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((flexGame S hh m q r z).advantage
    (distribution S m q h r z) (flexActor T z) k - 1/2)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_eq (q : Nat → Nat) : rawKI S hh A q = magnitude (totalRaw m q h hh S A) := by
  funext z k
  let D := (protocol S hh m q z).controller.source
  let μ := law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  exact congrArg ENNReal.ofReal (ki D.game A z (fun a ↦ a.player (q z+1)) μ k
    (fun a b ↦ D.measurable_accept _ _ _ _))

theorem flex_eq : flexKI S hh T = magnitude (totalFlex hh S T) := by
  funext z k
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  let μ := law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  have eq := ki D.game T z (fun a ↦ Tag.compile (Actor.select a)) μ k
    (fun _ _ ↦ D.measurable_accept _ _ _ _)
  unfold flexKI
  change ENNReal.ofReal ((game D.game (r z)).ki _ _ _) = _
  rw [show distribution S m q h r z = (uniform (r z)).prod μ from rfl, flexActor,eq]
  simp only [D,Game.outputProb,Source.compiled_run]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Private
