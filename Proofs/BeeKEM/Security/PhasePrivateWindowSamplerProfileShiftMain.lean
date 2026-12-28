module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShiftReduce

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

namespace Sampler.Profile.Shift

open Sampler (tries tries_pos tries_poly budget_poly)

variable (B : Options m q r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (only : Bool)

def RawFamily (q : Nat → Nat) := ∀ v i, ∃ B : Options m q r,
  RawInputs B hh S A ∧ At B.G B.d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) only v i

def FlexFamily := ∀ v i, ∃ B : Options m q r,
  FlexInputs B hh S T ∧ At B.G B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) only v i

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_main (correct : Negligible S.error) (active : RawFast q A)
    (fit : RawFamily hh S A only q) :
    RawSecure hh S A q ↔
      (only = true → Tally.FiniteBalance q (Private.direct (q := q) S hh
        (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) r)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cmp : UniformSmall (magnitude (target (q := q) hh S
      (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) only r
      (totalRaw m q h hh S A))) := by
    apply conclude
    intro v i
    obtain ⟨B,params,low⟩ := fit v i
    exact ⟨B,raw_close B hh S A room ok pm pq ph pr params active,low⟩
  obtain ⟨B,params,_⟩ := fit false 0
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq params.hk correct)
  have once : RawSecure hh S A q ↔ UniformSmall (rawKI S hh A q) :=
    ⟨fun x ↦ x.1,fun ki ↦ ⟨ki,rel,raw_score S hh A ki rel⟩⟩
  rw [once,raw_eq,← outside_iff]
  cases only
  · exact ⟨fun _ e ↦ (Bool.false_ne_true e).elim,fun _ ↦ cmp⟩
  rw [eq_self_iff_true,true_implies]
  exact Residual.Close.iff_small cmp

theorem flex_main (correct : Negligible S.error) (active : FlexFast T)
    (fit : FlexFamily hh S T only) :
    FlexSecure hh S T ↔
      (only = true → Tally.FiniteBalance q (Private.direct (q := q) S hh
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cmp : UniformSmall (magnitude (target (q := q) hh S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) only r
      (totalFlex hh S T))) := by
    apply conclude
    intro v i
    obtain ⟨B,params,low⟩ := fit v i
    exact ⟨B,flex_close B hh S T room ok pm pq ph pr params active,low⟩
  obtain ⟨B,params,_⟩ := fit false 0
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq params.hk correct)
  have once : FlexSecure hh S T ↔ UniformSmall (flexKI S hh T) :=
    ⟨fun x ↦ x.1,fun ki ↦ ⟨ki,rel,flex_score S hh T ki rel⟩⟩
  rw [once,flex_eq,← outside_iff]
  cases only
  · exact ⟨fun _ e ↦ (Bool.false_ne_true e).elim,fun _ ↦ cmp⟩
  rw [eq_self_iff_true,true_implies]
  exact Residual.Close.iff_small cmp

end Sampler.Profile.Shift

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
