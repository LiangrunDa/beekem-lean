module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonBound
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Common.Compile (OriginalGames DerivedGames)
open Varying (height poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits q p more : Nat → Nat} {M : Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {a : Nat → User M}

def originals (X : RawPolicy P bits (fun _ ↦ M) σ) (a : Nat → User M)
    (p more q : Nat → Nat) (A : Actors P bits (fun _ ↦ M)) : Prop :=
  RawClass X q A ∧ ∀ z, Policy (a z) (p z) (more z) (A z)

def tagged (X : FlexPolicy P bits (fun _ ↦ M) q σ) (a : Nat → User M)
    (p more : Nat → Nat) (A : Derived.Actors P bits (fun _ ↦ M) q) : Prop :=
  FlexClass X A ∧ ∀ z tag, Policy (a z) (p z) (more z) (A z tag)

variable (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (enough : ∀ z, edge (p z) (more z) ≤ q z + 1)

include v pq fixed small enough

theorem raw_secure {X : RawPolicy P bits (fun _ ↦ M) σ}
    (games : OriginalGames (h := height q) S len (engine (m := fun _ ↦ M) a p more q) X e)
    (base : X.base e fill pad) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (originals X a p more q) ∧ ∀ B, originals X a p more q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  rintro A ⟨⟨actor, allowed, rfl⟩, ok⟩
  exact raw_family (hh := Varying.positive q) (A := actor) v (PolyBound.const M) pq
    (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) enough games base allowed ok

theorem flex_secure {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := height q) S len (engine (m := fun _ ↦ M) a p more q) X enc)
    (base : X.base enc fill pad) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let eligible := fun B ↦ tagged X a p more (Derived.actors B)
    D.Secure eligible ∧ ∀ B, eligible B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨⟨actor, allowed, eq⟩, ok⟩
  rw [← eq] at ok ⊢
  exact flex_family (hh := Varying.positive q) (A := actor) v (PolyBound.const M) pq
    (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) enough parse games base allowed ok

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
