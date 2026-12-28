module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryZeroCondition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero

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

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def plain (q : Nat → Nat) (_ : Nat) := original q false A
def derived (_ : Nat) := tagged false T

theorem plain_ready (active : RawFast q A) : RawReady q (plain A q) :=
  Book.raw_constant _ (original_fast false active)

theorem derived_ready (active : FlexFast T) : FlexReady (derived T) :=
  Book.flex_constant _ (tagged_fast false active)

theorem plain_eq (q : Nat → Nat) (a j z : Nat) :
    rawRows (plain A q) q a j z = flipped (fun i x _ ↦ rawPlayer q A i x) a j z :=
  funext fun _ ↦ original_eq q false A j z

theorem derived_eq (a j z : Nat) :
    flexRows (derived T) a j z = flipped (flexPlayer T) a j z :=
  funext fun x ↦ tagged_eq q false T j z x

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {A T} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def RawWin (q : Nat → Nat) :=
  RawReliable S hh A q ∧ UniformSmall (rawExcess S hh A q)

def FlexWin :=
  FlexReliable S hh T ∧ UniformSmall (flexExcess S hh T)

def RawTest (unit : Nat → Nat) :=
  ∀ d, ∃ i, RawAt hh S room (plain A q) unit i d ∧ Accuracy (d+2)
    (magnitude (tailRisk (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) i d))

def FlexTest (unit : Nat → Nat) :=
  ∀ d, ∃ i, FlexAt hh S room (derived T) unit i d ∧ Accuracy (d+2)
    (magnitude (tailRisk hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T) i d))

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

variable {unit : Nat → Nat} (pu : PolyBound unit) (correct : Negligible S.error)
include ok pm pq ph pr pu correct

theorem raw_checked (active : RawFast q A) (test : RawTest hh S room A unit) :
    RawWin hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,entry,_⟩ := test 0
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq entry.hk correct)
  refine ⟨rel,raw_excess S hh A rel ?_⟩
  apply raw_lower hh S room (plain A q) ok pm pq ph pr pu (plain_ready A active)
  intro d
  obtain ⟨i,games,cheap⟩ := test d
  refine ⟨i,games,?_⟩
  rw [miss_eq (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)
    (rawRows (plain A q) q) (plain_eq A q)]
  exact cheap

theorem flex_checked (active : FlexFast T) (test : FlexTest hh S room T unit) :
    FlexWin hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,entry,_⟩ := test 0
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq entry.hk correct)
  refine ⟨rel,flex_excess S hh T rel ?_⟩
  apply flex_lower hh S room (derived T) ok pm pq ph pr pu (derived_ready T active)
  intro d
  obtain ⟨i,games,cheap⟩ := test d
  refine ⟨i,games,?_⟩
  rw [miss_eq hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)
    (flexRows (derived T)) (derived_eq T)]
  exact cheap

theorem raw_main (active : RawFast q A)
    (games : ∀ i d, RawAt hh S room (plain A q) unit i d)
    (test : Scores (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z)) : RawWin hh S A q := by
  apply raw_checked hh S room A ok pm pq ph pr pu correct active
  intro d
  obtain ⟨i,cheap⟩ := test d
  exact ⟨i,games i d,cheap⟩

theorem flex_main (active : FlexFast T)
    (games : ∀ i d, FlexAt hh S room (derived T) unit i d)
    (test : Scores hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T)) : FlexWin hh S T := by
  apply flex_checked hh S room T ok pm pq ph pr pu correct active
  intro d
  obtain ⟨i,cheap⟩ := test d
  exact ⟨i,games i d,cheap⟩

theorem raw_sublinear (active : RawFast q A)
    (games : ∀ i d, RawAt hh S room (plain A q) unit i d)
    (test : Sublinear (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z)) : RawWin hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_main hh S room A ok pm pq ph pr pu correct active games (test.scores pm pq)

theorem flex_sublinear (active : FlexFast T)
    (games : ∀ i d, FlexAt hh S room (derived T) unit i d)
    (test : Sublinear hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (flexPlayer T)) : FlexWin hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_main hh S room T ok pm pq ph pr pu correct active games (test.scores pm pq)

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary.Zero
