module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryRisk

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
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Window.Extra (expand)
open Training.Meter (records)
open Learning.Meter (TraceCode)

def rawRows (q : Nat → Nat) : Training.Panel.Players P bits m q :=
  fun a j z _ ↦ rawPlayer q (A a) j z

def flexRows : Training.Panel.Players P bits m q :=
  fun a ↦ flexPlayer (T a)

def rawCode (a j : Nat) : TraceCode (records (samples hh S (fun _ ↦ Data.unchanged)
    (rawRows A q) a j)) :=
  plainTrace S hh room (fix (A a) j)

def flexCode (a j : Nat) : TraceCode (records (samples hh S
    (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexRows T) a j)) :=
  derivedTrace S hh room (fix (T a) j)

def rawBook := built hh S (fun _ ↦ Data.unchanged) r (rawRows A q) A (rawCode hh S room A)
def flexBook := built hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexRows T) T
  (flexCode hh S room T)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

include ok pm pq ph pr

theorem raw_fast (ready : RawReady q A) (i d : Nat) : (rawBook hh S room A i d).Fast := by
  obtain ⟨u,pu,fee⟩ := ready.fixed
  refine book_fast A (rawCode hh S room A) (S.T.positive m q h) i d (seeded S m q h _) pm pq pr (coins_poly S ok pm pq ph i d) ready.1 ?_
  exact Training.Meter.simulate_uniform hh S.fill (fun z ↦ plain (S.e z)) S.pad
    (fun j ↦ Lottery.Audit.original q (fix (A (Nat.unpair j).1) (Nat.unpair j).2))
    (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ plain_matches (S.e z)) ok.bits pm pq ph
    ((S.fast ok).program pm pq ph)
    ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee (Nat.unpair j).1 (Nat.unpair j).2)⟩

theorem flex_fast (ready : FlexReady T) (i d : Nat) : (flexBook hh S room T i d).Fast := by
  obtain ⟨u,pu,fee⟩ := ready.fixed
  refine book_fast T (flexCode hh S room T) (S.T.positive m q h) i d (seeded S m q h _) pm pq pr (coins_poly S ok pm pq ph i d) ready.1 ?_
  exact Training.Meter.simulate_uniform hh S.fill (fun z ↦ derived (S.enc z)) S.pad
    (fun j ↦ fix (T (Nat.unpair j).1) (Nat.unpair j).2) (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ derived_matches (S.enc z) (S.parse z)) ok.bits pm pq ph
    ((S.fast ok).program pm pq ph) ⟨u,pu,fun j ↦ fee (Nat.unpair j).1 (Nat.unpair j).2⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def RawAt (unit : Nat → Nat) (i d : Nat) :=
  RawInputs (rawBook hh S room A i d) hh S (fun a ↦ expand (coins m q h S i d) (A a)) unit

def FlexAt (unit : Nat → Nat) (i d : Nat) :=
  FlexInputs (flexBook hh S room T i d) hh S (fun a ↦ expand (coins m q h S i d) (T a)) unit

variable {unit : Nat → Nat} (pu : PolyBound unit)
include pu

theorem raw_at (ready : RawReady q A) (i d : Nat) (params : RawAt hh S room A unit i d) :
    UpTo (deficit (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k))
      (magnitude (lossAt hh S (fun _ ↦ Data.unchanged) r (rawRows A q) A
        (rawCode hh S room A) i d)) :=
  raw_extra _ _ hh S A room ok pm pq ph pr (coins_poly S ok pm pq ph i d) pu
    (Training.count_poly pm pq i d) (raw_fast hh S room A ok pm pq ph pr ready i d) params ready

theorem flex_at (ready : FlexReady T) (i d : Nat) (params : FlexAt hh S room T unit i d) :
    UpTo (deficit (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k))
      (magnitude (lossAt hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (flexRows T) T (flexCode hh S room T) i d)) :=
  flex_extra _ _ hh S T room ok pm pq ph pr (coins_poly S ok pm pq ph i d) pu
    (Training.count_poly pm pq i d) (flex_fast hh S room T ok pm pq ph pr ready i d) params ready

theorem raw_lower (ready : RawReady q A)
    (params : ∀ d, ∃ i, RawAt hh S room A unit i d ∧ Accuracy (d+2)
      (magnitude (miss hh S (fun _ ↦ Data.unchanged) r (rawRows A q) i d))) :
    Lower (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Lower.of_upTo
  intro d
  obtain ⟨i,games,cheap⟩ := params d
  exact ⟨_,estimate A (rawCode hh S room A)
    (fun a j z _ ↦ Actor.originals_limit q (fix (A a) j) z) i d cheap,
    raw_at hh S room A ok pm pq ph pr pu ready i d games⟩

theorem flex_lower (ready : FlexReady T)
    (params : ∀ d, ∃ i, FlexAt hh S room T unit i d ∧ Accuracy (d+2)
      (magnitude (miss hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (flexRows T) i d))) :
    Lower (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Lower.of_upTo
  intro d
  obtain ⟨i,games,cheap⟩ := params d
  exact ⟨_,estimate T (flexCode hh S room T)
    (fun a j ↦ Actor.tagged_limit (fix (T a) j)) i d cheap,
    flex_at hh S room T ok pm pq ph pr pu ready i d games⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
