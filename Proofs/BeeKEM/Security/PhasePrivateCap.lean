module

public import Proofs.BeeKEM.Security.PhasePrivateFee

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

open Oracle.RandomBits (SameTraining clipped)

variable (U : Algorithms ι bits m q N) (unit : Nat → Nat)

theorem raw_directory (same : ∀ j d, SameTraining (U j d).plan J P h) :
    RandomBits.Original.Directory (raw D hh S room A U unit) (clipped q) := by
  rintro ⟨j,d⟩
  let c := U j d
  apply raw_stable A (rawCode D hh S room c d A) (D := rawTests hh S c d A J)
  intro i z k _
  have lim := Actor.originals_limit q (fix A i)
  have stable := same j d hh S.K S.e (fun _ ↦ Data.unchanged)
    (fun z _ ↦ rawPlayer q A i z) (S.T.draws m q h) (fun z _ ↦ lim z)
    (S.T.positive m q h) (BatchFit.trials m q c.groups c.width d)
  unfold rawTests Randomize.raw
  apply congrArg Phase.collect
  funext t
  exact Cap.raw_audit_eq J _ _ hh S.e S.fill S.pad _ (fun _ _ ↦ rfl)
    (stable t.val) lim false z k

theorem flex_directory (same : ∀ j d, SameTraining (U j d).plan J P h) :
    RandomBits.Tagged.Directory (flex D hh S room T U unit) (clipped q) := by
  rintro ⟨j,d⟩
  let c := U j d
  apply flex_stable T (flexCode D hh S room c d T) (D := flexTests hh S c d T J)
  intro i z k _
  have lim := Actor.tagged_limit (fix T i)
  have stable := same j d hh S.K S.e (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T i) (S.T.draws m q h) lim
    (S.T.positive m q h) (BatchFit.trials m q c.groups c.width d)
  unfold flexTests Randomize.flex
  apply congrArg Phase.collect
  funext t
  exact Cap.flex_audit_eq J _ _ hh S.e S.enc S.fill S.pad _ (fun _ _ ↦ rfl)
    (fun z k ↦ by funext d tag; exact congrFun (stable t.val z k) d) lim false z k

end Proofs.BeeKEM.Security.Live.Phase.Private
