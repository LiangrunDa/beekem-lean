module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryCondition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def RawTest (unit : Nat → Nat) :=
  ∀ b d, ∃ i, RawAt hh S room (raw b q A) unit i d ∧ Accuracy (d+2)
    (magnitude (tailRisk (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) b i d))

def FlexTest (unit : Nat → Nat) :=
  ∀ b d, ∃ i, FlexAt hh S room (flex b T) unit i d ∧ Accuracy (d+2)
    (magnitude (tailRisk hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T) b i d))

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

variable {unit : Nat → Nat} (pu : PolyBound unit)
include ok pm pq ph pr pu

theorem raw_ki (active : RawFast q A) (test : RawTest hh S room A unit) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_secure
  intro b
  apply raw_lower hh S room (raw b q A) ok pm pq ph pr pu (raw_ready q b A pq active)
  intro d
  obtain ⟨i,games,cheap⟩ := test b d
  refine ⟨i,games,?_⟩
  rw [miss_eq (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)
    b (rawRows (raw b q A) q) (fun a j z ↦ funext fun _ ↦ fixed_raw q b A a j z)]
  exact cheap

theorem flex_ki (active : FlexFast T) (test : FlexTest hh S room T unit) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_secure
  intro b
  apply flex_lower hh S room (flex b T) ok pm pq ph pr pu (flex_ready q b T pq active)
  intro d
  obtain ⟨i,games,cheap⟩ := test b d
  refine ⟨i,games,?_⟩
  rw [miss_eq hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)
    b (flexRows (flex b T)) (fun a j z ↦ funext fun t ↦ fixed_flex q b T a j z t)]
  exact cheap

variable (correct : Negligible S.error)
include correct

theorem raw_checked (active : RawFast q A) (test : RawTest hh S room A unit) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := raw_ki hh S room A ok pm pq ph pr pu active test
  obtain ⟨_,games,_⟩ := test true 0
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq games.hk correct)
  exact ⟨ki,rel,Private.raw_score S hh A ki rel⟩

theorem flex_checked (active : FlexFast T) (test : FlexTest hh S room T unit) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have ki := flex_ki hh S room T ok pm pq ph pr pu active test
  obtain ⟨_,games,_⟩ := test true 0
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq games.hk correct)
  exact ⟨ki,rel,Private.flex_score S hh T ki rel⟩

theorem raw_main (active : RawFast q A)
    (games : ∀ b i d, RawAt hh S room (raw b q A) unit i d)
    (test : ∀ b, Scores (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) b) : RawSecure hh S A q := by
  apply raw_checked hh S room A ok pm pq ph pr pu correct active
  intro b d
  obtain ⟨i,cheap⟩ := test b d
  exact ⟨i,games b i d,cheap⟩

theorem flex_main (active : FlexFast T)
    (games : ∀ b i d, FlexAt hh S room (flex b T) unit i d)
    (test : ∀ b, Scores hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T) b) : FlexSecure hh S T := by
  apply flex_checked hh S room T ok pm pq ph pr pu correct active
  intro b d
  obtain ⟨i,cheap⟩ := test b d
  exact ⟨i,games b i d,cheap⟩

theorem raw_sublinear (active : RawFast q A)
    (games : ∀ b i d, RawAt hh S room (raw b q A) unit i d)
    (test : ∀ b, Sublinear (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) b) : RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_main hh S room A ok pm pq ph pr pu correct active games
    (fun b ↦ (test b).scores pm pq)

theorem flex_sublinear (active : FlexFast T)
    (games : ∀ b i d, FlexAt hh S room (flex b T) unit i d)
    (test : ∀ b, Sublinear hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T) b) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_main hh S room T ok pm pq ph pr pu correct active games
    (fun b ↦ (test b).scores pm pq)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
