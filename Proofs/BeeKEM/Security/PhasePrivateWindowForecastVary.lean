module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastOptions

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

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Forecast

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def RawModels (q : Nat → Nat) : Prop :=
  ∀ i, ∃ (C : Models m q r) (a : Nat → Nat) (b : Nat) (unit : Nat → Nat),
    Fast C ∧ PolyBound (fun z ↦ 2^(a z)) ∧ PolyBound unit ∧
    ((layout C).rates a b).RawInputs hh S (Extra.expand (extra m q a b) A) unit ∧
    Accurate C a b hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) i

theorem raw_family (pm : PolyBound m) (pq : PolyBound q)
    (models : RawModels hh S A q) :
    Options.RawFamily hh S A q := by
  intro i
  obtain ⟨C,a,b,unit,ready,pa,pu,valid,precise⟩ := models i
  exact ⟨options C a b pm pq pa pu ready,valid,
    exact_risk C a b hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) pm pq pa pu ready precise⟩

def FlexModels : Prop :=
  ∀ i, ∃ (C : Models m q r) (a : Nat → Nat) (b : Nat) (unit : Nat → Nat),
    Fast C ∧ PolyBound (fun z ↦ 2^(a z)) ∧ PolyBound unit ∧
    ((layout C).rates a b).FlexInputs hh S (Extra.expand (extra m q a b) T) unit ∧
    Accurate C a b hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) i

theorem flex_family (pm : PolyBound m) (pq : PolyBound q)
    (models : FlexModels hh S T) :
    Options.FlexFamily hh S T := by
  intro i
  obtain ⟨C,a,b,unit,ready,pa,pu,valid,precise⟩ := models i
  exact ⟨options C a b pm pq pa pu ready,valid,
    exact_risk C a b hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) pm pq pa pu ready precise⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_vary (correct : Negligible S.error) (active : RawFast q A)
    (models : RawModels hh S A q) : RawSecure hh S A q :=
  Options.raw_main hh S A room ok pm pq ph pr correct active
    (raw_family hh S A pm pq models)

theorem flex_vary (correct : Negligible S.error) (active : FlexFast T)
    (models : FlexModels hh S T) : FlexSecure hh S T :=
  Options.flex_main hh S T room ok pm pq ph pr correct active
    (flex_family hh S T pm pq models)

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
