module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeelRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Oracle MeasureTheory
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open FixedCoins (raw flex)
open Varying (height poly_height)

variable {P : Nat → Suite} {σ : Nat → Type} {bits q N : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {M : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Sampling.Setup P bits) (ok : A.Fast) (pq : PolyBound q) (pn : PolyBound N)
    (correct : Negligible A.error) (load : Timely D) (r : Nat)

include ok pq pn correct load

local notation "alg" => directory bits N M pq r

theorem raw_secure {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw alg D A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw alg D A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw alg D A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad)
    (scope : ∀ X, RawClass Z q X → Scope J (Varying.positive q) A.K A.e
      (fun _ ↦ Data.unchanged) (fun z _ ↦ X z) r) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    L.experiment.Secure (RawClass Z q) ∧ ∀ X, RawClass Z q X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  apply Plain.secure_full
  intro X hx
  have rare := (scope X hx).rare A.S
  obtain ⟨a,allowed,rfl⟩ := hx
  have result := Product.raw_main (D := D) (hh := Varying.positive q) (Z := Z)
    A ok (PolyBound.const M) pq (poly_height pq) pn (fun _ ↦ Nat.lt_succ_self _)
    correct load (Mixed.catalog (software bits (fun _ ↦ M) q N))
    (fun z ↦ positive M (q z) r) (factor_poly M pq r) (PolyBound.const 1)
    (Mixed.fast (width_poly (PolyBound.const M) pq) (software_ready ..))
    hk se out base allowed rare
  exact ⟨result.1,result.2.1⟩

theorem flex_secure {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex alg D A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex alg D A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad)
    (scope : ∀ X, FlexClass Z (Derived.actors X) → Scope J (Varying.positive q) A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Derived.actors X) r) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    L.Secure (fun X ↦ FlexClass Z (Derived.actors X)) ∧ ∀ X, FlexClass Z (Derived.actors X) →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  apply Derived.secure_full
  intro X hx
  have rare := (scope X hx).rare A.S
  obtain ⟨a,allowed,same⟩ := hx
  rw [← same] at rare ⊢
  have result := Product.flex_main (D := D) (hh := Varying.positive q) (Z := Z)
    A ok (PolyBound.const M) pq (poly_height pq) pn (fun _ ↦ Nat.lt_succ_self _)
    correct load (Mixed.catalog (software bits (fun _ ↦ M) q N))
    (fun z ↦ positive M (q z) r) (factor_poly M pq r) (PolyBound.const 1)
    (Mixed.fast (width_poly (PolyBound.const M) pq) (software_ready ..))
    hk se base allowed rare
  exact ⟨result.1,result.2.1⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows
