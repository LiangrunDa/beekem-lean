module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMain
public import Proofs.BeeKEM.Security.LotteryCostProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {r : Nat}

open IdealSecret SingleChallenge
open Common.Pack.Meter (Bundle Routines Timed)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Lottery (RawPolicy FlexPolicy)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {interpret : ∀ z, Bits (bits z) → (P z).SK}

open Varying (height poly_height)
open Lottery.Audit (RawClass FlexClass)

variable {M : Nat} {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat}
    {Z : Bundle.Class (fun _ ↦ M) q (counts (fun _ ↦ M) q r)}
    (v : Dual.Consistent K S) (pn : PolyBound bits) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

def Original (r : Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (X : RawPolicy P bits (fun _ ↦ M) σ) (q : Nat → Nat)
    (A : Players (User M) P bits) : Prop :=
  RawClass X q A ∧ Scoped (m := fun _ ↦ M) (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged)
    (fun z _ ↦ A z) r

def Tagged (r : Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (enc : ∀ z, (P z).DK → Bits (bits z))
    (interpret : ∀ z, Bits (bits z) → (P z).SK) (X : FlexPolicy P bits (fun _ ↦ M) q σ)
    (A : Derived.Static P bits M q) : Prop :=
  FlexClass X (Derived.actors A) ∧ Scoped (Varying.positive q) K e S
    (fun z ↦ Derived.transform (enc z) (interpret z)) (Derived.actors A) r

include v pn pq fixed small

theorem raw_secure {Y : RawPolicy P bits (fun _ ↦ M) σ}
    (G : Bundle.RawGames (height q) Z Y S len e) (base : Y.base e fill pad)
    (admit : Z (schedule (fun _ ↦ M) q r) (bundle _ _ _)) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (Original r K e S Y q) ∧ ∀ A, Original r K e S Y q A →
      (D.runs A).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess A) := by
  apply Plain.secure_full
  rintro A ⟨⟨actor,accepted,rfl⟩,allowed⟩
  have bound := raw_metered (hh := Varying.positive q) (A := actor)
    v (PolyBound.const M) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pn
    allowed G base accepted admit
  exact ⟨bound.1,bound.2.1⟩

theorem flex_secure {Y : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (G : Bundle.FlexGames (height q) Z Y S len e enc) (base : Y.base enc fill pad)
    (admit : Z (schedule (fun _ ↦ M) q r) (bundle _ _ _)) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc interpret
    D.Secure (Tagged r K e S enc interpret Y) ∧ ∀ A, Tagged r K e S enc interpret Y A →
      (Derived.executions M q (height q) (Varying.positive q) K e enc interpret A).Correct D.law ∧
      UniformSmall (D.excess A) := by
  apply Derived.secure_full
  rintro A ⟨⟨actor,accepted,same⟩,allowed⟩
  rw [← same] at allowed ⊢
  have bound := flex_metered (hh := Varying.positive q) (A := actor)
    v (PolyBound.const M) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pn
    parse allowed G base accepted admit
  exact ⟨bound.1,bound.2.1⟩

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
