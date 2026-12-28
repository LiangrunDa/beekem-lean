module

public import Proofs.BeeKEM.Security.PhasePrivateWindowOptions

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

namespace Options

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def RawFamily (q : Nat → Nat) := ∀ i, ∃ B : Options m q r,
  B.Raw hh S A ∧ Accuracy i (magnitude (B.rawRisk hh S A))

def FlexFamily := ∀ i, ∃ B : Options m q r,
  B.Flex hh S T ∧ Accuracy i (magnitude (B.flexRisk hh S T))

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

theorem raw_ki (active : RawFast q A) (fit : RawFamily hh S A q) :
    UniformSmall (rawKI S hh A q) := by
  apply UpTo.all
  intro i
  obtain ⟨B,params,low⟩ := fit i
  exact ⟨_,low,B.raw_up hh S A room ok pm pq ph pr params active⟩

theorem raw_main (correct : Negligible S.error) (active : RawFast q A)
    (fit : RawFamily hh S A q) : RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := raw_ki hh S A room ok pm pq ph pr active fit
  obtain ⟨B,params,_⟩ := fit 0
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (Book.RawInputs.hk params) correct)
  exact ⟨ki,rel,raw_score S hh A ki rel⟩

theorem flex_ki (active : FlexFast T) (fit : FlexFamily hh S T) :
    UniformSmall (flexKI S hh T) := by
  apply UpTo.all
  intro i
  obtain ⟨B,params,low⟩ := fit i
  exact ⟨_,low,B.flex_up hh S T room ok pm pq ph pr params active⟩

theorem flex_main (correct : Negligible S.error) (active : FlexFast T)
    (fit : FlexFamily hh S T) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := flex_ki hh S T room ok pm pq ph pr active fit
  obtain ⟨B,params,_⟩ := fit 0
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (Book.FlexInputs.hk params) correct)
  exact ⟨ki,rel,flex_score S hh T ki rel⟩

end Options

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
