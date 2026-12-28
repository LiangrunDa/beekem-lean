module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

namespace Forecast

variable (C : Models m q r) (d : Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Moment

open Counting.Moment
open Counting (Tickets)

def cost : Weight (Tickets S m q h r) :=
  fun z k u ↦ price d (C z u.1 k).value k (Counting.record hh S f X r z k u) z

def Moderate := ∃ c, Bound q (cost C d hh S f X) c

theorem moderate_iff : Moderate C d hh S f X ↔ ∃ c, Tail q (cost C d hh S f X) c :=
  iff_tail _ _

theorem counted {c : Nat} (hd : 0 < d) (h : Bound q (cost C d hh S f X) c) (i : Nat) :
    Counting.At hh S f X (failed C (allowance d (c+i)) (errors d (c+i))) i := by
  apply at_precision _ _ h i
  intro z k u hu
  exact expensive d _ _ _ hd _ _ ((failed_iff C _ _ z u.1 k _).mp hu)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_main (correct : Negligible S.error) (active : RawFast q A)
    (hd : 0 < d) (fast : Fast C)
    (valid : ∀ i, ∃ unit, PolyBound unit ∧
      ((layout C).rates (allowance d i) (errors d i)).RawInputs hh S
        (Extra.expand (extra m q (allowance d i) (errors d i)) A) unit)
    (estimate : Moderate C d hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q := by
  obtain ⟨c,h⟩ := estimate
  apply raw_vary hh S A room ok pm pq ph pr correct active
  intro i
  obtain ⟨unit,pu,v⟩ := valid (c+i)
  exact ⟨C,allowance d (c+i), errors d (c+i),unit,fast,allowance_poly d _,pu,v,
    (accurate_iff _ _ _ _ _ _ _ (fun j z _ ↦ Actor.originals_limit q (fix A j) z) i).mpr
      (counted C d hh S _ _ hd h i)⟩

theorem flex_main (correct : Negligible S.error) (active : FlexFast T)
    (hd : 0 < d) (fast : Fast C)
    (valid : ∀ i, ∃ unit, PolyBound unit ∧
      ((layout C).rates (allowance d i) (errors d i)).FlexInputs hh S
        (Extra.expand (extra m q (allowance d i) (errors d i)) T) unit)
    (estimate : Moderate C d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (flexPlayer T)) :
    FlexSecure hh S T := by
  obtain ⟨c,h⟩ := estimate
  apply flex_vary hh S T room ok pm pq ph pr correct active
  intro i
  obtain ⟨unit,pu,v⟩ := valid (c+i)
  exact ⟨C,allowance d (c+i), errors d (c+i),unit,fast,allowance_poly d _,pu,v,
    (accurate_iff _ _ _ _ _ _ _ (fun j ↦ Actor.tagged_limit (fix T j)) i).mpr
      (counted C d hh S _ _ hd h i)⟩

end Moment
end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
