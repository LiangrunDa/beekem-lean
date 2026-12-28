module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetDenied

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def tests (P : Nat → Suite) (bits m : Nat → Nat) :
    Route.Plans P bits m (fun z ↦ ViewState (User (m z))) (fun _ ↦ Bool) :=
  fun _ ↦ check _ _

def active (q : Nat → Nat) (B : Original P bits m σ r) :=
  Route.raw (tests P bits m) (fun _ ↦ true) q B

def marked := Route.flex (tests P bits m) (fun _ ↦ true) T

def Valid (q : Nat → Nat) (B : Original P bits m σ r) :=
  Route.RawLocked (tests P bits m) (fun _ ↦ true) q B

def TaggedValid := Route.FlexLocked (tests P bits m) (fun _ ↦ true) T

theorem raw_active (one : RawOnce q A) (fee : RawFast q A) :
    RawFast q (active q A) ∧ RawOnce q (active q A) ∧ Valid q (active q A) :=
  ⟨fee.guard ⟨_,PolyBound.const 24,fun _ ↦ checked _ _⟩ false,
    Route.raw_once (tests P bits m) A _ one,Route.raw_locked (tests P bits m) A _ q⟩

theorem flex_active (one : FlexOnce T) (fee : FlexFast T) :
    FlexFast (marked T) ∧ FlexOnce (marked T) ∧ TaggedValid (marked T) :=
  ⟨fee.guard ⟨_,PolyBound.const 24,fun _ ↦ checked _ _⟩ false,
    Route.flex_once (tests P bits m) T _ one,Route.flex_locked (tests P bits m) T _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem raw_zero (q : Nat → Nat) (z k : Nat) :
    Route.partRaw (tests P bits m) A S hh q z k false = 0 := by
  let D := protocol S hh m q z
  have eq (j : Nat) (x : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
    same D Data.unchanged k x _ ((tests P bits m z).locked false (rawPlayer q A j z))
      (fun _ ↦ true) (fun _ ↦ false)
  simp only [D,protocol,Data.original] at eq
  simp only [Route.partRaw,Plain.rate,diff,Game.outputProb,eq,sub_self,Phase.mean_zero]

theorem flex_zero (z k : Nat) :
    Route.partFlex (tests P bits m) T S hh z k false = 0 := by
  let D := protocol S hh m q z
  have eq (j : Nat) (x : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
    same D (Derived.transform (S.enc z) (S.decode z)) k x _
      ((tests P bits m z).locked false (flexPlayer T j z (Derived.tags x.1)))
      (fun _ ↦ true) (fun _ ↦ false)
  simp only [D,protocol] at eq
  simp only [Route.partFlex,Derived.rate,diff,Data.derivedEvent,eq,sub_self,Phase.mean_zero]

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_ki (one : RawOnce q A) :
    rawKI S hh (active q A) q = rawKI S hh A q := by
  funext z k
  rw [raw_eq,raw_eq,magnitude,magnitude,active,Route.raw_part,
    Route.raw_sum (tests P bits m) A S hh one,Fintype.sum_bool,raw_zero,add_zero]

theorem flex_ki (one : FlexOnce T) :
    flexKI S hh (marked T) = flexKI S hh T := by
  funext z k
  rw [flex_eq,flex_eq,magnitude,magnitude,marked,Route.flex_part,
    Route.flex_sum (tests P bits m) T S hh one,Fintype.sum_bool,flex_zero,add_zero]

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
