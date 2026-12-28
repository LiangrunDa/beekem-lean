module

public import Proofs.BeeKEM.Security.PhaseCostPruneAdviceMain
public import Proofs.BeeKEM.Security.PhaseLearningPruneAdviceCounts
public import Proofs.BeeKEM.Security.LotteryCostProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Pack (Feature Online)
open Pack.Meter (Slicer)
open Cost (Tick)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Compile (OriginalTests DerivedTests)
open Batch.Path
open Residual (Amount magnitude)
open scoped ENNReal
open Teach.Meter.Catalog (constant_ready)
open Greedy.Meter (catalog_ready)
open Varying (height poly_height)
open Lottery.Audit (RawClass FlexClass)
open SingleChallenge

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h B : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

def singles (q : Nat → Nat) : Cuts q (Wide.budget q) := fun z ↦ Partition.singles (q z)

def reader (q : Nat → Nat) : Schedules (singles q) := fun z ↦ Phase.Meter.singles (q z)

def constantCode (bits m q : Nat → Nat) : Programs
    (Greedy.Meter.fields (Teach.Meter.Catalog.constant m q) bits (Wide.budget q)) :=
  Greedy.Meter.programs (Teach.Meter.Catalog.constant m q) bits (Wide.budget q)

theorem constant_ready_at (bits m q : Nat → Nat) : Greedy.Meter.Ready (constantCode bits m q) :=
  catalog_ready _ _ _ (constant_ready m q)

variable {pos : ∀ z, 0 < B z} {K : ∀ z, Keys (P z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pB : PolyBound B) {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pq pB

section Player

include pm ph room

theorem raw_counts {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames h (reader q) (constantCode bits m q) pos Z S len e)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Counts (singles q) hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) B) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_full v pb pm pq ph (pq.add (PolyBound.const 1)) pB (PolyBound.const 1) fixed small room
    (Grouped.Meter.singles_timely q) (constant_ready_at bits m q) G base actor (ok.full _)

theorem flex_counts {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h (reader q) (constantCode bits m q) pos Z S len e enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Counts (singles q) hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) B) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  flex_full v pb pm pq ph (pq.add (PolyBound.const 1)) pB (PolyBound.const 1) fixed small room
    (Grouped.Meter.singles_timely q) (constant_ready_at bits m q) parse G base actor (ok.full _)

end Player

variable {M : Nat}

theorem raw_secure {Z : RawPolicy P bits (fun _ ↦ M) σ}
    (G : RawGames (height q) (reader q) (constantCode bits (fun _ ↦ M) q) pos Z S len e)
    (base : Z.base e fill pad)
    (scope : ∀ A, RawClass Z q A → Counts (singles q) (Varying.positive q) K e
      (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) B) :
    let L := protocol q (height q) (Varying.positive q) K e S M
    L.experiment.Secure (RawClass Z q) ∧ ∀ A, RawClass Z q A →
      (L.runs A).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess A) := by
  apply Plain.secure_full
  intro A ha
  have ok := scope A ha
  obtain ⟨a,allowed,rfl⟩ := ha
  have h := raw_counts v pb (PolyBound.const M) pq (poly_height pq) pB fixed small
    (fun _ ↦ Nat.lt_succ_self _) G base allowed ok
  exact ⟨h.1,h.2.1⟩

theorem flex_secure {Z : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames (height q) (reader q) (constantCode bits (fun _ ↦ M) q) pos Z S len e enc)
    (base : Z.base enc fill pad)
    (scope : ∀ A, FlexClass Z (Derived.actors A) →
      Counts (singles q) (Varying.positive q) K e
        (fun z ↦ Derived.transform (enc z) (decode z)) (Derived.actors A) B) :
    let L := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    L.Secure (fun A ↦ FlexClass Z (Derived.actors A)) ∧ ∀ A, FlexClass Z (Derived.actors A) →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode A).Correct L.law ∧
      UniformSmall (L.excess A) := by
  apply Derived.secure_full
  intro A ha
  have ok := scope A ha
  obtain ⟨a,allowed,same⟩ := ha
  rw [← same] at ok ⊢
  have h := flex_counts v pb (PolyBound.const M) pq (poly_height pq) pB fixed small
    (fun _ ↦ Nat.lt_succ_self _) parse G base allowed ok
  exact ⟨h.1,h.2.1⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter
