module

public import Proofs.BeeKEM.Security.PhasePrivateSparseSecure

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

theorem raw_sparse_iff
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room (rawGuard F A q false) catalog unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room (rawGuard F A q false) catalog unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room (rawGuard F A q false) catalog unit)))
    (active : RawFast q A)
    : RawSecure hh S A q ↔ UniformSmall (magnitude (rawMissed l S hh A q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lower := raw_secure (U := catalog) (schedule q) hh S room (rawGuard F A q false)
    ok pm pq ph (PolyBound.const 1) pr pu time fixed correct hk se out
    (active.guard (affordable P bits l pm pq) false) (raw_sparse_covered l S hh A pm pq false)
  rw [← raw_missed]
  have same := raw_continuation F S hh A lower.1
  refine ⟨fun secure ↦ same.mp secure.1,fun small ↦ ?_⟩
  have adv := same.mpr small
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨adv,rel,raw_score S hh A adv rel⟩

theorem flex_sparse_iff
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room (flexGuard F T false) catalog unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room (flexGuard F T false) catalog unit)))
    (active : FlexFast T)
    : FlexSecure hh S T ↔ UniformSmall (magnitude (flexMissed l S hh T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have lower := flex_secure (U := catalog) (schedule q) hh S room (flexGuard F T false)
    ok pm pq ph (PolyBound.const 1) pr pu time fixed correct hk se
    (active.guard (affordable P bits l pm pq) false) (flex_sparse_covered l S hh T pm pq false)
  rw [← flex_missed]
  have same := flex_continuation F S hh T lower.1
  refine ⟨fun secure ↦ same.mp secure.1,fun small ↦ ?_⟩
  have adv := same.mpr small
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq hk correct)
  exact ⟨adv,rel,flex_score S hh T adv rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
