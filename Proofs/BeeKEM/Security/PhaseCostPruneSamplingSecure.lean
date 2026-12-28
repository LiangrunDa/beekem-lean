module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingError

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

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

include ok pq pn pw correct load ready

theorem raw_secure {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : Average.Honest A.T A.e A.S (RandomBits.Original.sharedClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z)))
    (se : RandomBits.CPA A.S (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Root A.S A.e (RandomBits.Original.publicClass A.T
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (scope : ∀ X, RawClass Z q X → Bounded J (Varying.positive q) A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) F) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  exact Average.raw_secure (D := D) (V := V) (Z := Z) A.consistent ok.bits pq pn pw
    (A.correct correct) (A.fast ok) A.law load A.independent ready hk se out base scope

theorem flex_secure {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : Average.Honest A.T A.e A.S (RandomBits.Tagged.sharedClass A.T
      (flex (exactEnd V (PolyBound.const M) pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (se : RandomBits.CPA A.S (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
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
  exact Average.flex_secure (D := D) (V := V) (Z := Z) A.consistent ok.bits pq pn pw
    (A.correct correct) (A.fast ok) A.law load A.independent ready A.parse A.uniformKey
    hk se base scope

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
