module

public import Proofs.BeeKEM.Security.PhasePrivatePaired
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Paired

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Filtered.Direct (cuts schedule)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Training.Paired (SeedPair)
open Training.Paired.Meter (test)

abbrev rawProgram (j : Nat) :=
  Joint.Meter.simulate (schedule q) hh S.fill (fun z ↦ plain (S.e z)) S.pad
    (Lottery.Audit.original q (fix A j)) (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ plain_matches (S.e z))

abbrev flexProgram (j : Nat) :=
  Joint.Meter.simulate (schedule q) hh S.fill (fun z ↦ derived (S.enc z)) S.pad
    (fix T j) (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ derived_matches (S.enc z) (S.parse z))

def rawTest (i d z k : Nat) (s : SeedPair r bits m q (S.T.width m q h) i d z) :=
  test A (rawProgram hh S room A) (S.T.positive m q h) i d z k s

def flexTest (i d z k : Nat) (s : SeedPair r bits m q (S.T.width m q h) i d z) :=
  test T (flexProgram hh S room T) (S.T.positive m q h) i d z k s

theorem raw_value (i d z k : Nat) (s : SeedPair r bits m q (S.T.width m q h) i d z) :
    (rawTest hh S room A i d z k s).value =
      Training.Paired.joint r (rawLogs hh S A q) i d z (cap (q z+1) k) s :=
  Training.Paired.Meter.value A (rawProgram hh S room A) (S.T.positive m q h)
    (fun j z _ ↦ Actor.originals_limit q (fix A j) z) i d z k s

theorem flex_value (i d z k : Nat) (s : SeedPair r bits m q (S.T.width m q h) i d z) :
    (flexTest hh S room T i d z k s).value =
      Training.Paired.joint r (flexLogs hh S T) i d z (cap (q z+1) k) s :=
  Training.Paired.Meter.value T (flexProgram hh S room T) (S.T.positive m q h)
    (fun j ↦ Actor.tagged_limit (fix T j)) i d z k s

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r)

include ok pm pq ph

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
include pr in
theorem short (i d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card (SeedPair r bits m q (S.T.width m q h) i d z)) :=
  Training.Paired.Meter.short pm ok.bits pq pr ((S.fast ok).short pm pq ph) i d

theorem raw_fast (active : RawFast q A) (i d : Nat) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ s, (rawTest hh S room A i d z k s).steps ≤ p z := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine Training.Paired.Meter.timed A (rawProgram hh S room A) _ pm pq active.1 ?_ i d
  exact simulate_fast _ _ _ _ _ _ _ _ _ _ ok.bits (PolyBound.const 1).clog_two pm pq ph
    ((S.fast ok).program pm pq ph) ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee j)⟩
    (Grouped.Meter.whole_timely q)

theorem flex_fast (active : FlexFast T) (i d : Nat) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ s, (flexTest hh S room T i d z k s).steps ≤ p z := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine Training.Paired.Meter.timed T (flexProgram hh S room T) _ pm pq active.1 ?_ i d
  exact simulate_fast _ _ _ _ _ _ _ _ _ _ ok.bits (PolyBound.const 1).clog_two pm pq ph
    ((S.fast ok).program pm pq ph) ⟨u,pu,fee⟩ (Grouped.Meter.whole_timely q)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit : Nat → Nat}
    (pu : PolyBound unit) (correct : Negligible S.error)

include pr pu correct

theorem raw_sublinear
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room A (single bits pm pq) unit)))
    (active : RawFast q A)
    (sample : Training.Paired.Sublinear r (rawLogs hh S A q)) :
    RawSecure hh S A q ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q A i z) r) := by
  exact raw_main hh S room A ok pm pq ph pr pu correct hk se out active
    (sample.counts pm pq (S.T.positive m q h))

theorem flex_sublinear
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room T (single bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room T (single bits pm pq) unit)))
    (active : FlexFast T)
    (sample : Training.Paired.Sublinear r (flexLogs hh S T)) :
    FlexSecure hh S T ↔ Tally.FiniteBalance q
      (direct (q := q) S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T) r) := by
  exact flex_main hh S room T ok pm pq ph pr pu correct hk se active
    (sample.counts pm pq (S.T.positive m q h))

end Proofs.BeeKEM.Security.Live.Phase.Private.Paired
