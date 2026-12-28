module

public import Proofs.BeeKEM.Security.PhasePrivateCap
public import Proofs.BeeKEM.Security.PhasePrivateClose
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryCriterion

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (D : Schedules J) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (c : Algorithm bits m q N) (d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (rawTotal flexTotal magnitude)
open Randomize (product)
open Learning.Joint (perStage)
open Learning.BatchFit.Prune.Sampling.Unary (residual)
open Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

noncomputable def totalRaw (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (S : Setup P bits) (A : Original P bits m σ r) : Amount :=
  Randomize.avg (count r) fun i ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q A i)

noncomputable def totalFlex : Amount :=
  Randomize.avg (count r) fun i ↦ flexTotal hh S.K S.e S.S (flexPlayer T i) S.enc S.decode

noncomputable def restRaw (J : Cuts q N) : Amount :=
  Randomize.avg (count r) fun i ↦ residual S J hh (fun _ ↦ Data.unchanged)
    (fun z _ ↦ rawPlayer q A i z) c d

noncomputable def restFlex (J : Cuts q N) : Amount :=
  Randomize.avg (count r) fun i ↦ residual S J hh
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T i) c d

local notation "w" => S.T.width m q h
local notation "pw" => S.T.positive m q h
local notation "t" => BatchFit.trials m q c.groups c.width d
local notation "base" => BatchFit.rolls bits m q w c.groups c.width d
local notation "span" => BatchFit.slots bits m q N w c.groups c.width d

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
include pm pq ph room

theorem raw_prune (G : OriginalGames m q h (product (count r) span) S.S S.e)
    (issued : G.Runs (Randomize.raw (count r) (rawTests hh S c d A J) false)) :
    Residual.Close (perStage N (totalRaw m q h hh S A)) (restRaw hh S c d A J) := by
  let V := fun i j ↦ plan J hh S c d (fun _ ↦ Data.unchanged)
    (fun z _ ↦ rawPlayer q A i z) j
  refine raw_close (hh := hh) (A := rawPlayer q A) (r := r)
    J S.fill S.pad S.consistent pm pq ph room (BatchFit.positive bits m q _ _ d pw)
    c.few V (fun i ↦ Actor.originals_limit q (fix A i))
    (fun _ _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl)) G ?_
  have eq : Randomize.raw (count r) (fun i ↦ Randomize.raw base (fun j ↦
      ByKey.rawTests J (V i j) hh S.e S.fill S.pad (rawPlayer q A i))) false =
      Randomize.raw (count r) (rawTests hh S c d A J) false := by
    funext z k
    apply congrArg Phase.collect
    funext i
    exact congrFun (congrFun (Joint.Meter.score_raw J (fun _ _ _ _ ↦ false) base
      hh S.e S.fill S.pad (V i.val) (rawPlayer q A i.val)) z) k
  rw [eq]
  exact issued

theorem flex_prune (G : DerivedGames m q h S.S S.enc)
    (issued : G.Runs (Randomize.flex (count r) (flexTests hh S c d T J) false)) :
    Residual.Close (perStage N (totalFlex hh S T)) (restFlex hh S c d T J) := by
  let V := fun i j ↦ ByKey.lift (plan J hh S c d (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T i) j)
  refine flex_close (hh := hh) (A := flexPlayer T) (r := r)
    J S.fill S.pad S.consistent pm pq ph room (BatchFit.positive bits m q _ _ d pw)
    c.few V S.parse (fun i ↦ Actor.tagged_limit (fix T i))
    (fun _ _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl)) G ?_
  have eq : Randomize.flex (count r) (fun i ↦ Randomize.flex base (fun j ↦
      ByKey.flexTests J (V i j) hh S.e S.enc S.fill S.pad (flexPlayer T i))) false =
      Randomize.flex (count r) (flexTests hh S c d T J) false := by
    funext z k
    apply congrArg Phase.collect
    funext i
    exact congrFun (congrFun (Joint.Meter.score_flex J (fun _ _ _ _ ↦ false) base
      hh S.e S.fill S.pad (V i.val) S.enc (flexPlayer T i.val)) z) k
  rw [eq]
  exact issued

end Proofs.BeeKEM.Security.Live.Phase.Private
