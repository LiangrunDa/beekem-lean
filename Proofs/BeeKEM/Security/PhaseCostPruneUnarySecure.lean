module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingSecure
public import Proofs.BeeKEM.Security.OracleRandomBitsCapPrune
public import Proofs.BeeKEM.Security.OracleRandomBitsCapUnary
public import Proofs.BeeKEM.Security.OracleUnaryPrimitives

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Unary

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Oracle
open FixedCoins (raw flex Bounded exactEnd)
open SingleChallenge
open Varying (height)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {σ : Nat → Type} {bits q N W : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {M : Nat}
    {F : Fields bits (fun _ ↦ M) q N W} {V : Programs F}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits) (ok : A.Fast) (pq : PolyBound q)
    (pn : PolyBound N) (pw : PolyBound W) (correct : Negligible A.error)
    (load : Timely D) (ready : Greedy.Meter.Ready V)
    (st : ∀ z k, F z k = F z (RandomBits.clipped q z k))

include ok pq pn pw correct load ready st

theorem raw_secure {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (scope : ∀ X, RawClass Z q X → Bounded J (Varying.positive q) A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) F) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable := RandomBits.Original.exactEnd (codes := V) (pm := PolyBound.const M)
    (pq := pq) (pW := pw) (ready := ready) (D := D) (T := A.T) (S := A.S) (e := A.e)
    (h := height q) (Z := Z) st
  exact Sampling.raw_secure (D := D) (V := V) (Z := Z) A ok pq pn pw correct load ready
    (hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (stable.keys_stabilize A.S)))
    (se.full pq (A.fast ok) A.law (stable.ciphers_stabilize A.S))
    (out.full pq (A.fast ok) A.law ok.bits (stable.outputs_stabilize A.S A.e)) base scope

theorem flex_secure {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
      (flex (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
      (flex (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (scope : ∀ X, FlexClass Z (Derived.actors X) → Bounded J (Varying.positive q) A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) F) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ∧ ∀ X, FlexClass Z (Derived.actors X) →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable := RandomBits.Tagged.exactEnd (codes := V) (pm := PolyBound.const M)
    (pq := pq) (pW := pw) (ready := ready) (D := D) (T := A.T) (S := A.S) (e := A.e)
    (h := height q) (Z := Z) (enc := A.enc) st
  exact Sampling.flex_secure (D := D) (V := V) (Z := Z) A ok pq pn pw correct load ready
    (hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (stable.keys_stabilize A.S)))
    (se.full pq (A.fast ok) A.law (stable.ciphers_stabilize A.S))
    base scope

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Unary
