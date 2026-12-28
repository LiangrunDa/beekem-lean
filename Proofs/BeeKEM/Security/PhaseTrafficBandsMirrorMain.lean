module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorSchedule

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

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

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

section Rates

variable {hh : ∀ z, 0 < h z} (v : Dual.Consistent K S) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

include v pm pq ph fixed small room

theorem raw_main {A : Actors P bits m} (r : Nat)
    (queries : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Scope (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) r)
    (G : OriginalGames m q h (sizes m q r) S e)
    (fit : G.Runs ((plan m q r).rawTests hh fill pad e A)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧ UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  Online.raw_main (plan m q r) v pm pq ph (total_poly pm pq r) fixed small room
    queries (reads _ _) (covered _ _ _ _ _ _ ok) G fit

theorem flex_main {A : Derived.Actors P bits m q} (r : Nat)
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (queries : ∀ z tags, Game.QueryBound (A z tags) (q z+1))
    (ok : Scope hh K e S (fun z ↦ Derived.transform (enc z) (interpret z)) A r)
    (G : DerivedGames m q h S enc)
    (fit : G.Runs ((plan m q r).flexTests hh fill pad e enc A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc interpret) ∧
      Derived.Reliable m q h hh K e S A enc interpret ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc interpret) :=
  Online.flex_main (plan m q r) v pm pq ph (total_poly pm pq r) fixed small room
    parse queries (reads _ _) (covered _ _ _ _ _ _ ok) G fit

variable {σ : Nat → Type}
    {len : ∀ z, (P z).SK → Nat} (pn : PolyBound bits)

include pn

theorem raw_metered {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (ok : Scope (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) r)
    (G : Bundle.RawGames h (Permitted m q r) Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  (implementation m q r).raw_main v pn pm pq ph (total_poly pm pq r) fixed small room (cheap pm pq r)
    (reads _ _) (covered _ _ _ _ _ _ ok) G base actor permitted

theorem flex_metered {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (ok : Scope hh K e S (fun z ↦ Derived.transform (enc z) (interpret z)) (Actor.tagged A) r)
    (G : Bundle.FlexGames h (Permitted m q r) Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc interpret) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc interpret ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc interpret) :=
  (implementation m q r).flex_main v pn pm pq ph (total_poly pm pq r) fixed small room (cheap pm pq r)
    parse (reads _ _) (covered _ _ _ _ _ _ ok) G base actor permitted

end Rates

open Varying (height poly_height)
open Lottery.Audit (RawClass FlexClass)

variable {M : Nat} {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat}
    (v : Dual.Consistent K S) (pn : PolyBound bits) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

def Original (r : Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (X : RawPolicy P bits (fun _ ↦ M) σ) (q : Nat → Nat)
    (A : Players (User M) P bits) : Prop :=
  RawClass X q A ∧ Scope (m := fun _ ↦ M) (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged)
    (fun z _ ↦ A z) r

def Tagged (r : Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (enc : ∀ z, (P z).DK → Bits (bits z))
    (interpret : ∀ z, Bits (bits z) → (P z).SK) (X : FlexPolicy P bits (fun _ ↦ M) q σ)
    (A : Derived.Static P bits M q) : Prop :=
  FlexClass X (Derived.actors A) ∧ Scope (Varying.positive q) K e S
    (fun z ↦ Derived.transform (enc z) (interpret z)) (Derived.actors A) r

include v pn pq fixed small

theorem raw_secure {Y : RawPolicy P bits (fun _ ↦ M) σ}
    (G : Bundle.RawGames (height q) (Permitted (fun _ ↦ M) q r) Y S len e) (base : Y.base e fill pad) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (Original r K e S Y q) ∧ ∀ A, Original r K e S Y q A →
      (D.runs A).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess A) := by
  apply Plain.secure_full
  rintro A ⟨⟨actor,accepted,rfl⟩,allowed⟩
  have bound := raw_metered (hh := Varying.positive q) (A := actor)
    v (PolyBound.const M) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pn
    allowed G base accepted
  exact ⟨bound.1,bound.2.1⟩

theorem flex_secure {Y : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (interpret z) (e z))
    (G : Bundle.FlexGames (height q) (Permitted (fun _ ↦ M) q r) Y S len e enc) (base : Y.base enc fill pad) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc interpret
    D.Secure (Tagged r K e S enc interpret Y) ∧ ∀ A, Tagged r K e S enc interpret Y A →
      (Derived.executions M q (height q) (Varying.positive q) K e enc interpret A).Correct D.law ∧
      UniformSmall (D.excess A) := by
  apply Derived.secure_full
  rintro A ⟨⟨actor,accepted,same⟩,allowed⟩
  rw [← same] at allowed ⊢
  have bound := flex_metered (hh := Varying.positive q) (A := actor)
    v (PolyBound.const M) pq (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pn
    parse allowed G base accepted
  exact ⟨bound.1,bound.2.1⟩

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
