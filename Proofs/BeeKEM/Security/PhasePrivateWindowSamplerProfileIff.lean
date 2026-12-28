module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileSplit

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

namespace Sampler.Profile

open Sampler (tries tries_pos tries_poly budget_poly)

variable (B : Options m q r) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def RawMatches (q : Nat → Nat) := ∀ i, ∃ B : Options m q r,
  RawInputs B hh S A ∧ Matching B.G B.d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) i

def FlexMatches := ∀ i, ∃ B : Options m q r,
  FlexInputs B hh S T ∧ Matching B.G B.d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) i

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_equiv (active : RawFast q A) (fit : RawMatches hh S A q) :
    UniformSmall (rawKI S hh A q) ↔ Tally.FiniteBalance q
      (Private.direct (q := q) S hh (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) r) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_eq,← outside_iff]
  apply Residual.Close.iff_small
  apply UpTo.all
  intro i
  obtain ⟨B,params,low⟩ := fit i
  have close := raw_close B hh S A room ok pm pq ph pr params active
  exact ⟨_,(matching_iff _ _ _ _ _ _ B.hd i).mp low,reduce _ _ _ _ _ _ B.hd close⟩

theorem raw_iff (correct : Negligible S.error) (active : RawFast q A)
    (fit : RawMatches hh S A q) :
    RawSecure hh S A q ↔ Tally.FiniteBalance q
      (Private.direct (q := q) S hh (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z) r) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← raw_equiv hh S A room ok pm pq ph pr active fit]
  refine ⟨fun x ↦ x.1,fun ki ↦ ?_⟩
  obtain ⟨B,params,_⟩ := fit 0
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq params.hk correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_equiv (active : FlexFast T) (fit : FlexMatches hh S T) :
    UniformSmall (flexKI S hh T) ↔ Tally.FiniteBalance q
      (Private.direct (q := q) S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_eq,← outside_iff]
  apply Residual.Close.iff_small
  apply UpTo.all
  intro i
  obtain ⟨B,params,low⟩ := fit i
  have close := flex_close B hh S T room ok pm pq ph pr params active
  exact ⟨_,(matching_iff _ _ _ _ _ _ B.hd i).mp low,reduce _ _ _ _ _ _ B.hd close⟩

theorem flex_iff (correct : Negligible S.error) (active : FlexFast T)
    (fit : FlexMatches hh S T) :
    FlexSecure hh S T ↔ Tally.FiniteBalance q
      (Private.direct (q := q) S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← flex_equiv hh S T room ok pm pq ph pr active fit]
  refine ⟨fun x ↦ x.1,fun ki ↦ ?_⟩
  obtain ⟨B,params,_⟩ := fit 0
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq params.hk correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Sampler.Profile

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
