module

public import Proofs.BeeKEM.Security.LotteryCostFiniteEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret Batch.Path
open Varying (height poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits q d : Nat → Nat} {M : Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {len : ∀ z, (P z).SK → Nat} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

section Raw

variable {X : RawPolicy P bits (fun _ ↦ M) σ}
    (v : Dual.Consistent K S) (pq : PolyBound q) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : RawGames (h := height q) S len (pinProgram (fun _ ↦ M) q d) X e)
    (base : X.base e fill pad)

include v pq pd fixed small games base

theorem raw_test_iff :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ↔ ∀ C, RawPolicy.Allowed X q C →
      Balanced (Varying.positive q) fill (fun z ↦ plain (e z)) pad (original q C) S d := by
  have member := fun C (ok : RawPolicy.Allowed X q C) ↦
    raw_finite (hh := Varying.positive q) v (PolyBound.const M) pq (poly_height pq) pd
      fixed small (fun _ ↦ Nat.lt_succ_self _) games base ok
  constructor
  · intro secure C ok
    exact (member C ok).2.1.mp (secure _ ⟨C, ok, rfl⟩).2
  · rintro good A ⟨C,ok,rfl⟩
    have res := (member C ok).2
    exact (Plain.certified ⟨res.1.mpr (good C ok), res.2⟩).1

theorem raw_of_balance (good : ∀ C, RawPolicy.Allowed X q C →
    Balanced (Varying.positive q) fill (fun z ↦ plain (e z)) pad (original q C) S d) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  rintro A ⟨C,ok,rfl⟩
  have res := (raw_finite (hh := Varying.positive q) v (PolyBound.const M) pq (poly_height pq)
    pd fixed small (fun _ ↦ Nat.lt_succ_self _) games base ok).2
  exact ⟨res.1.mpr (good C ok), res.2⟩

theorem raw_of_infrequent (good : ∀ C, RawPolicy.Allowed X q C →
    let test := Infrequent (Varying.positive q) fill (fun z ↦ plain (e z)) pad (original q C) S
    test (fun _ ↦ .uncovered) ∧ test (fun z ↦ .overflow (d z))) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  raw_of_balance v pq pd fixed small games base fun C ok ↦ balanced (good C ok).1 (good C ok).2

end Raw

section Flex

variable {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : FlexGames (h := height q) S len (pinProgram (fun _ ↦ M) q d) X enc)
    (base : X.base enc fill pad)

include parse v pq pd fixed small games base

theorem flex_test_iff :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    D.Secure (fun B ↦ FlexClass X (Derived.actors B)) ↔ ∀ C, FlexPolicy.Allowed X C →
      Balanced (Varying.positive q) fill (fun z ↦ derived (enc z)) pad C S d := by
  have member := fun C (ok : FlexPolicy.Allowed X C) ↦
    flex_finite (hh := Varying.positive q) parse v (PolyBound.const M) pq (poly_height pq) pd
      fixed small (fun _ ↦ Nat.lt_succ_self _) games base ok
  constructor
  · intro secure C ok
    apply (member C ok).2.1.mp
    have eq := Derived.actors_plays (Meter.Actor.tagged C)
    have bound := (Derived.indistinguishable_iff _ _ _ _ _ _ _ _ _ _).mp
      (secure (Derived.plays (Meter.Actor.tagged C)) ⟨C, ok, eq.symm⟩)
    rwa [eq] at bound
  · intro good B ok
    apply (Derived.indistinguishable_iff _ _ _ _ _ _ _ _ _ _).mpr
    obtain ⟨C, source, eq⟩ := ok
    rw [← eq]
    exact (member C source).2.1.mpr (good C source)

theorem flex_of_balance (good : ∀ C, FlexPolicy.Allowed X C →
    Balanced (Varying.positive q) fill (fun z ↦ derived (enc z)) pad C S d) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨C,ok,eq⟩
  have res := (flex_finite (hh := Varying.positive q) parse v (PolyBound.const M)
    pq (poly_height pq) pd fixed small (fun _ ↦ Nat.lt_succ_self _) games base ok).2
  rw [← eq]
  exact ⟨res.1.mpr (good C ok), res.2⟩

theorem flex_of_infrequent (good : ∀ C, FlexPolicy.Allowed X C →
    let test := Infrequent (Varying.positive q) fill (fun z ↦ derived (enc z)) pad C S
    test (fun _ ↦ .uncovered) ∧ test (fun z ↦ .overflow (d z))) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  flex_of_balance parse v pq pd fixed small games base fun C ok ↦ balanced (good C ok).1 (good C ok).2

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
