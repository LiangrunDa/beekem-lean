module

public import Proofs.BeeKEM.Security.PhasePrivateSparseEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (l : Nat)
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Learning.BatchFit.Prune
open Traffic.LongWindow.Sparse (grouped programs ready size_poly)
open Filtered.Direct (schedule cuts)

local notation "F" => restrictUsers P bits m q l

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Oracle
variable {unit : Nat → Nat} (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (correct : Negligible S.error)

local notation "catalog" => grouped bits l pm pq
local notation "time" => (Grouped.Meter.whole_timely q)
local notation "fixed" => (sparse_training (h := h) (P := P) (bits := bits) l pm pq)

include ok pm pq ph pr pu correct

theorem raw_sparse
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit)))
    (out : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit)))
    (active : RawFast q A)
    (rare : UniformSmall (rawFailure l S hh A q)) :
    RawSecure hh S A q :=
  raw_guarded (U := catalog) F S hh A (schedule q) room ok pm pq ph (PolyBound.const 1)
    pr pu time fixed (affordable P bits l pm pq) correct hk se out active
    (raw_sparse_covered l S hh A pm pq) (raw_failure l S hh A rare)

theorem flex_sparse
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room (flexGuard F T b) catalog unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room (flexGuard F T b) catalog unit)))
    (active : FlexFast T)
    (rare : UniformSmall (flexFailure l S hh T)) :
    FlexSecure hh S T :=
  flex_guarded (U := catalog) F S hh T (schedule q) room ok pm pq ph (PolyBound.const 1)
    pr pu time fixed (affordable P bits l pm pq) correct hk se active
    (flex_sparse_covered l S hh T pm pq) (flex_failure l S hh T rare)

end Proofs.BeeKEM.Security.Live.Phase.Private
