module

public import Proofs.BeeKEM.Security.PhaseCostPruneAtomicMain
public import Proofs.BeeKEM.Security.LotteryCostProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins

open BatchFit.Meter (Codes Fast)
open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

open Oracle

open SingleChallenge
open Varying (height poly_height)
open Lottery.Audit (RawClass FlexClass)

variable {ι : Type*} {P : Nat → Suite} {σ : Nat → Type} {bits m q h N W : Nat → Nat}
    {J : Cuts q N} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {hh : ∀ z, 0 < h z}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {T : Primitive P} {D : Schedules J}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def Bounded (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) : Prop :=
  ∃ r err, UniformSmall (magnitude err) ∧ Supported J hh K e S f A F (fun _ ↦ r+2) err

variable {M : Nat} {F : Fields bits (fun _ ↦ M) q N W} {V : Programs F}
    (v : Dual.Consistent K S) (pb : PolyBound bits) (pq : PolyBound q)
    (pn : PolyBound N) (pw : PolyBound W)
    {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (ready : Greedy.Meter.Ready V)

include v pb pq pn pw fixed small tape law load independent ready

theorem raw_secure {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (hk : Atomic.HKR S (Atomic.Original.sharedClass S
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D T S e (height q) Z)))
    (se : Atomic.CPA S (Atomic.length P bits) (Atomic.Original.encryptionClass S
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D T S e (height q) Z)))
    (out : Atomic.Root S e (Atomic.Original.publicClass S
      (raw (exactEnd V (PolyBound.const M) pq pw ready) D T S e (height q) Z)))
    (base : Z.base e fill pad)
    (scope : ∀ A, RawClass Z q A → Bounded J (Varying.positive q) K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) F) :
    let L := protocol q (height q) (Varying.positive q) K e S M
    L.experiment.Secure (RawClass Z q) ∧ ∀ A, RawClass Z q A →
      (L.runs A).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess A) := by
  apply Plain.secure_full
  intro A ha
  obtain ⟨r,err,rare,ok⟩ := scope A ha
  obtain ⟨a,allowed,rfl⟩ := ha
  have h := raw_main (hh := Varying.positive q) v pb (PolyBound.const M) pq
    (poly_height pq) pn fixed small (fun _ ↦ Nat.lt_succ_self _) tape law load independent
    hk se out base allowed (of_supported V (PolyBound.const M) pq pw ready rare ok)
  exact ⟨h.1,h.2.1⟩

theorem flex_secure {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (hk : Atomic.HKR S (Atomic.Tagged.sharedClass S
      (flex (exactEnd V (PolyBound.const M) pq pw ready) D T S e (height q) Z enc)))
    (se : Atomic.CPA S (Atomic.length P bits) (Atomic.Tagged.encryptionClass S
      (flex (exactEnd V (PolyBound.const M) pq pw ready) D T S e (height q) Z enc)))
    (base : Z.base enc fill pad)
    (scope : ∀ A, FlexClass Z (Derived.actors A) → Bounded J (Varying.positive q) K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) (Derived.actors A) F) :
    let L := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    L.Secure (fun A ↦ FlexClass Z (Derived.actors A)) ∧ ∀ A, FlexClass Z (Derived.actors A) →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode A).Correct L.law ∧
      UniformSmall (L.excess A) := by
  apply Derived.secure_full
  intro A ha
  obtain ⟨r,err,rare,ok⟩ := scope A ha
  obtain ⟨a,allowed,same⟩ := ha
  rw [← same] at ok ⊢
  have h := flex_main (hh := Varying.positive q) v pb (PolyBound.const M) pq
    (poly_height pq) pn fixed small (fun _ ↦ Nat.lt_succ_self _) tape law load independent
    parse uniformKey hk se base allowed (of_supported V (PolyBound.const M) pq pw ready rare ok)
  exact ⟨h.1,h.2.1⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.FixedCoins
