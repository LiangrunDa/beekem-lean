module

public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret Batch.Path
open Varying (height poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits q d : Nat → Nat} {M : Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {len : ∀ z, (P z).SK → Nat} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem RawClass.few {X : RawPolicy P bits (fun _ ↦ M) σ} {A : Players (User M) P bits}
    (ok : RawClass X q A) :
    Pins.Few (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ A z) (Cover.need q) := by
  obtain ⟨C, _, rfl⟩ := ok
  exact Pins.few _ _ _ _ _ _ fun z _ ↦ Meter.Actor.originals_limit q C z

theorem FlexClass.few {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {A : Derived.Selected P bits M q} (ok : FlexClass X A)
    (f : ∀ z, Transform (Draw (P z) M (q z) (height q z)) (bits z)) :
    Pins.Few (Varying.positive q) K e S f A (Cover.need q) := by
  obtain ⟨C, _, rfl⟩ := ok
  exact Pins.few _ _ _ _ _ _ (Meter.Actor.tagged_limit C)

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
    (few : ∀ A, RawClass X q A → Pins.Few (q := q) (Varying.positive q) K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) d)

include v pq pd fixed small games base few

theorem raw_member (A : Players (User M) P bits) (ok : RawClass X q A) :
    (UniformSmall (advantage (fun _ ↦ M) q (height q) (Varying.positive q) K e S A) ↔
      SmallResidue (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) ∧
    Reliable (fun _ ↦ M) q (height q) (Varying.positive q) K e S A := by
  have count := few A ok
  obtain ⟨C, actor, rfl⟩ := ok
  exact pin_raw v (PolyBound.const M) pq (poly_height pq) pd fixed small
    (fun _ ↦ Nat.lt_succ_self _) count games base actor

theorem raw_iff :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ↔
      ∀ A, RawClass X q A →
        SmallResidue (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) := by
  constructor
  · intro secure A ok
    exact (raw_member v pq pd fixed small games base few A ok).1.mp (secure A ok).2
  · intro residual A ok
    have member := raw_member v pq pd fixed small games base few A ok
    exact (Plain.certified ⟨member.1.mpr (residual A ok), member.2⟩).1

theorem raw_secure (residual : ∀ A, RawClass X q A →
    SmallResidue (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  intro A ok
  have member := raw_member v pq pd fixed small games base few A ok
  exact ⟨member.1.mpr (residual A ok), member.2⟩

theorem raw_clear (full : ∀ A, RawClass X q A →
    Clear (q := q) (Varying.positive q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  raw_secure v pq pd fixed small games base few fun A ok ↦ (full A ok).small

end Raw

section Flex

variable {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : FlexGames (h := height q) S len (pinProgram (fun _ ↦ M) q d) X enc)
    (base : X.base enc fill pad)
    (few : ∀ A, FlexClass X A → Pins.Few (Varying.positive q) K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) A d)

include parse v pq pd fixed small games base few

theorem flex_member (A : Derived.Selected P bits M q) (ok : FlexClass X A) :
    (UniformSmall (Derived.advantage (fun _ ↦ M) q (height q) (Varying.positive q) K e S A enc decode) ↔
      SmallResidue (Varying.positive q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) ∧
    Derived.Reliable (fun _ ↦ M) q (height q) (Varying.positive q) K e S A enc decode := by
  have count := few A ok
  obtain ⟨C, actor, rfl⟩ := ok
  exact pin_flex parse v (PolyBound.const M) pq (poly_height pq) pd fixed small
    (fun _ ↦ Nat.lt_succ_self _) count games base actor

theorem flex_iff :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    D.Secure (fun B ↦ FlexClass X (Derived.actors B)) ↔
      ∀ A, FlexClass X A →
        SmallResidue (Varying.positive q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A := by
  constructor
  · intro secure A ok
    have member := flex_member parse v pq pd fixed small games base few A ok
    apply member.1.mp
    have eq := Derived.actors_plays A
    have admissible : FlexClass X (Derived.actors (Derived.plays A)) := eq.symm ▸ ok
    have bound := (Derived.indistinguishable_iff _ _ _ _ _ _ _ _ _ _).mp
      (secure (Derived.plays A) admissible)
    rw [eq] at bound
    exact bound
  · intro residual B ok
    have member := flex_member parse v pq pd fixed small games base few _ ok
    exact (Derived.indistinguishable_iff _ _ _ _ _ _ _ _ _ _).mpr (member.1.mpr (residual _ ok))

theorem flex_secure (residual : ∀ A, FlexClass X A →
    SmallResidue (Varying.positive q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  intro B ok
  have member := flex_member parse v pq pd fixed small games base few _ ok
  exact ⟨member.1.mpr (residual _ ok), member.2⟩

theorem flex_clear (full : ∀ A, FlexClass X A →
    Clear (Varying.positive q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  flex_secure parse v pq pd fixed small games base few fun A ok ↦ (full A ok).small

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
