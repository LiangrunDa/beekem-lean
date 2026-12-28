module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open SingleChallenge
open HeldOut (Trace)
open Polar.Stagger (Local Routes field fields programs)
open LocalCycles (Row Reached base history)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height)
open Oracle
open Polar.Stagger.Roster (schedule)

variable {P : Nat → Suite} {bits q : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (A : Setup P bits) (M : Nat) (pq : PolyBound q)

abbrev software (bits : Nat → Nat) (M : Nat) {q : Nat → Nat} (pq : PolyBound q) :=
  FixedCoins.exactEnd (programs bits (fun _ ↦ M) q (fun _ ↦ 1))
    (PolyBound.const M) pq (PolyBound.const 2) (Polar.Stagger.ready (PolyBound.const M) pq)

noncomputable abbrev rawTests :=
  FixedCoins.raw (software bits M pq) (schedule q) A.T A.S A.e (height q)
    (rawPolicy A (fun _ ↦ M))

noncomputable abbrev flexTests :=
  FixedCoins.flex (software bits M pq) (schedule q) A.T A.S A.e (height q)
    (flexPolicy A (fun _ ↦ M) q) A.enc

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (ok : A.Fast) (correct : Negligible A.error)

include ok correct

theorem raw_secure
    (hk : RandomBits.Unary.HKR A.S A.T q
      (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T (rawTests A M pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A M pq)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T (rawTests A M pq))) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    let Z := rawPolicy A (fun _ ↦ M)
    L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) :=
  Sampling.Unary.raw_secure (V := programs bits (fun _ ↦ M) q (fun _ ↦ 1))
    (Z := rawPolicy A (fun _ ↦ M)) (D := schedule q) A ok pq (PolyBound.const 1)
    (PolyBound.const 2) correct (Grouped.Meter.whole_timely q)
    (Polar.Stagger.ready (PolyBound.const M) pq) (fun _ _ ↦ rfl) hk se out
    ⟨rfl,rfl,rfl⟩ raw_scope

theorem flex_secure
    (hk : RandomBits.Unary.HKR A.S A.T q
      (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T (flexTests A M pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A M pq))) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    let Z := flexPolicy A (fun _ ↦ M) q
    L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ∧ ∀ X, FlexClass Z (Derived.actors X) →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) :=
  Sampling.Unary.flex_secure (V := programs bits (fun _ ↦ M) q (fun _ ↦ 1))
    (Z := flexPolicy A (fun _ ↦ M) q) (D := schedule q) A ok pq (PolyBound.const 1)
    (PolyBound.const 2) correct (Grouped.Meter.whole_timely q)
    (Polar.Stagger.ready (PolyBound.const M) pq) (fun _ _ ↦ rfl) hk se
    ⟨rfl,rfl,rfl⟩ (fun _ h ↦ flex_scope _ h)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster
