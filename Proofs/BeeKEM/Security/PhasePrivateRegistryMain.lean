module

public import Proofs.BeeKEM.Security.PhasePrivateRegistryCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Registry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ τ : Nat → Type}

open Traffic.ScanRows.Audit (Good clipped clip_fast probe)
open Agreement.Observe (protect)
open Agreement.Observe.Windows (margin)
open Learning.BatchFit.Prune
open Filtered.Direct (schedule cuts)

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (H : Traffic.ScanRows.Family m q L W) (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "F" => guard P bits H

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Oracle
variable {unit : Nat → Nat} (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (correct : Negligible S.error)

variable (pL : PolyBound L) (pW : PolyBound W) (fast : H.Fast)

local notation "catalog" => (Traffic.ScanRows.Family.directory (bits := bits) pm pq
  (clipped H) pL pW (clip_fast H fast))
local notation "time" => (Grouped.Meter.whole_timely q)
local notation "fixed" => (training (h := h) (P := P) (bits := bits) H pm pq pL pW fast)

include ok pm pq ph pr pu correct

theorem raw_main
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit)))
    (out : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room (rawGuard F A q b) catalog unit)))
    (active : RawFast q A)
    (rare : UniformSmall (rawFailure H S hh A)) :
    RawSecure hh S A q :=
  raw_guarded (U := catalog) F S hh A (schedule q) room ok pm pq ph (PolyBound.const 1)
    pr pu time fixed (affordable P bits H pm pq pL fast) correct hk se out active
    (raw_covered H S hh A pm pq pL pW fast) (by rwa [raw_failure])

theorem flex_main
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room (flexGuard F T b) catalog unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room (flexGuard F T b) catalog unit)))
    (active : FlexFast T)
    (rare : UniformSmall (flexFailure H S hh T)) :
    FlexSecure hh S T :=
  flex_guarded (U := catalog) F S hh T (schedule q) room ok pm pq ph (PolyBound.const 1)
    pr pu time fixed (affordable P bits H pm pq pL fast) correct hk se active
    (flex_covered H S hh T pm pq pL pW fast) (by rwa [flex_failure])

end Proofs.BeeKEM.Security.Live.Phase.Private.Registry
