module

public import Proofs.BeeKEM.Security.CommonIntervalFamily
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open MeasureTheory IdealSecret Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Compile (Schedule Readers ReadTime OriginalGames DerivedGames unrestrictedReaders read_all)
open Varying (height poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits q p : Nat → Nat} {M : Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {use : Schedule (fun _ ↦ M)} {U : Readers use}

variable (v : Dual.Consistent K S) (pq : PolyBound q)
  (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq fixed small

section Raw

variable {X : RawPolicy P bits (fun _ ↦ M) σ}

theorem raw_secure_for (pp : PolyBound p) (access : ReadTime U p)
    (games : OriginalGames (h := height q) S len (engine q U) X e) (base : X.base e fill pad)
    (reads : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Public.Reads (fun a c ↦ use z k a c = true) (A z))
    (cover : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Covered (q := q z) (Varying.positive q z) (K z) (e z) Data.unchanged (S z)
        (fun _ ↦ A z) k (use z k)) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  intro A ok
  have read := reads A ok
  have good := cover A ok
  obtain ⟨actor, allowed, rfl⟩ := ok
  exact raw_family (hh := Varying.positive q) (A := actor) v (PolyBound.const M) pq
    (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pp access read games base allowed good

theorem raw_secure
    (games : OriginalGames (h := height q) S len
      (engine q (unrestrictedReaders (fun _ ↦ M))) X e)
    (base : X.base e fill pad)
    (cover : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Covered (q := q z) (Varying.positive q z) (K z) (e z) Data.unchanged (S z)
        (fun _ ↦ A z) k (all M)) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  raw_secure_for v pq fixed small (PolyBound.const 1) (read_all (fun _ ↦ M))
    games base (fun _ _ _ _ _ ↦ reads_all _) cover

end Raw

section Flex

variable {X : FlexPolicy P bits (fun _ ↦ M) q σ}
  {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
  (parse : ∀ z, Function.LeftInverse (decode z) (e z))

include parse

theorem flex_secure_for (pp : PolyBound p) (access : ReadTime U p)
    (games : DerivedGames (h := height q) S len (engine q U) X enc)
    (base : X.base enc fill pad)
    (reads : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k → ∀ t,
      Public.Reads (fun a c ↦ use z k a c = true) (A z t))
    (cover : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k →
      Covered (Varying.positive q z) (K z) (e z) (Derived.transform (enc z) (decode z))
        (S z) (A z) k (use z k)) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let eligible := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure eligible ∧ ∀ B, eligible B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  intro B ok
  have read := reads _ ok
  have good := cover _ ok
  obtain ⟨actor, allowed, eq⟩ := ok
  rw [← eq] at read good ⊢
  exact flex_family (hh := Varying.positive q) (A := actor) v (PolyBound.const M) pq
    (poly_height pq) fixed small (fun _ ↦ Nat.lt_succ_self _) pp access parse read games base
    allowed good

theorem flex_secure
    (games : DerivedGames (h := height q) S len
      (engine q (unrestrictedReaders (fun _ ↦ M))) X enc)
    (base : X.base enc fill pad)
    (cover : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k →
      Covered (Varying.positive q z) (K z) (e z) (Derived.transform (enc z) (decode z))
        (S z) (A z) k (all M)) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let eligible := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure eligible ∧ ∀ B, eligible B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  flex_secure_for v pq fixed small parse (PolyBound.const 1) (read_all (fun _ ↦ M))
    games base (fun _ _ _ _ _ _ ↦ reads_all _) cover

end Flex
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
