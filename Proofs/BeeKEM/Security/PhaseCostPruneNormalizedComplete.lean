module

public import Proofs.BeeKEM.Security.PhaseCostPruneNormalizedIff
public import Proofs.BeeKEM.Security.PhaseCostPruneReliability

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Normalized

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Oracle
open Residual (magnitude)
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
    (pn : PolyBound N) (pw : PolyBound W)
    (load : Timely D) (ready : Greedy.Meter.Ready V)

open Wide.Select.Meter (Actor)

variable (correct : Negligible A.error)
include ok pq pn pw load ready correct

theorem raw_complete {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (raw (catalog V pq pw ready) D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (r d : Nat) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    (L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X)) ↔
    ∀ X, RawClass Z q X → UniformSmall (magnitude (remaining A J F
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) r d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have iff := raw_iff (D := D) (V := V) (Z := Z) A ok pq pn pw load ready hk se out base r d
  refine ⟨fun h ↦ iff.mp h.1,fun rem ↦ ?_⟩
  apply Plain.secure_full
  intro X allow
  have sec := iff.mpr rem X allow
  refine ⟨sec.2,?_⟩
  obtain ⟨C,_,same⟩ := allow
  rw [← same]
  exact A.raw_reliable (Varying.positive q) (PolyBound.const M) pq (Varying.poly_height pq)
    (fun _ ↦ Nat.le_succ _) (A.from_hkr ok pq hk correct) (Actor.originals_limit q C)

theorem flex_complete {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass A.T
      (flex (catalog V pq pw ready) D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (r d : Nat) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    (L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ∧ ∀ X, FlexClass Z (Derived.actors X) →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X)) ↔
    ∀ X, FlexClass Z (Derived.actors X) → UniformSmall (magnitude (remaining A J F
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) r d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have iff := flex_iff (D := D) (V := V) (Z := Z) A ok pq pn pw load ready hk se base r d
  refine ⟨fun h ↦ iff.mp h.1,fun rem ↦ ?_⟩
  apply Derived.secure_full
  intro X allow
  have sec := iff.mpr rem X allow
  refine ⟨(Derived.indistinguishable_iff ..).mp sec,?_⟩
  obtain ⟨C,_,same⟩ := allow
  rw [← same]
  exact A.flex_reliable (Varying.positive q) (PolyBound.const M) pq (Varying.poly_height pq)
    (fun _ ↦ Nat.le_succ _) (A.from_hkr ok pq hk correct) (Actor.tagged_limit C)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Normalized
