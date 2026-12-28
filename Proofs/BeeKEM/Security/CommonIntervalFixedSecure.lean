module

public import Proofs.BeeKEM.Security.CommonIntervalFixed
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Compile (Catalog Schedule Readers OriginalTests DerivedTests unrestrictedReaders unconditional)
open Compile.Coverage (RawPair FlexPair)
open Residual (magnitude)

variable {M : Nat} {q h a bits w : Nat → Nat} {C : Catalog (fun _ ↦ M) q w}
    {use : Schedule (fun _ ↦ M)} {r : Residual.Rules (fun _ ↦ M)}
    {U : Readers use} {R : Compile.Checks r}

variable {P : Nat → Suite} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    (T : Picks C a) (dual : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (pa : PolyBound a) (fixed : Dual.Fixed S ε) (tiny : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include dual pq ph pa fixed tiny room

section Raw

variable {X : RawPolicy P bits (fun _ ↦ M) σ}

theorem raw_secure (valid : ValidChecks q U R)
    (reads : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Public.Reads (Sample.accesses (use z k)) (A z))
    (rare : ∀ A, RawClass X q A →
      Sample.Rare C use r hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z) a)
    (games : OriginalTests S len (RawPair (Advice.search (compact T) U) R X h) X.unit e)
    (base : X.base e fill pad) :
    let D := protocol q h hh K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  intro A ok
  have read := reads A ok
  have low := rare A ok
  obtain ⟨actor, allowed, rfl⟩ := ok
  exact raw_family (A := actor) T dual (PolyBound.const M) pq ph pa fixed tiny room valid
    read low games base allowed

theorem raw_all
    (rare : ∀ A, RawClass X q A → UniformSmall (magnitude
      (Sample.densityLoss C (fun _ _ ↦ all M) (Sample.unrestricted _) hh K e
        (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z) a)))
    (games : OriginalTests S len (RawPair (Advice.search (compact T) (unrestrictedReaders _))
      (unconditional _) X h) X.unit e) (base : X.base e fill pad) :
    let D := protocol q h hh K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  refine raw_secure T dual pq ph pa fixed tiny room (check_all _ _) ?_
    (fun A ok ↦ (Sample.rare_all ..).mpr (rare A ok)) games base
  intro A _ z _ _
  change Public.Reads (fun a c ↦ all M a c = true) _
  simpa only [all, eq_self] using Public.Reads.all (A z)

end Raw

section Flex

variable {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))

include parse

theorem flex_secure (valid : ValidChecks q U R)
    (reads : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k → ∀ t,
      Public.Reads (Sample.accesses (use z k)) (A z t))
    (rare : ∀ A, FlexClass X A →
      Sample.Rare C use r hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A a)
    (games : DerivedTests S len (FlexPair (Advice.search (compact T) U) R X h) X.unit enc)
    (base : X.base enc fill pad) :
    let D := Derived.family M q h hh K e S enc decode
    let classOf := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure classOf ∧ ∀ B, classOf B →
      (Derived.executions M q h hh K e enc decode B).Correct D.law ∧ UniformSmall (D.excess B) := by
  apply Derived.secure_full
  intro B ok
  have read := reads _ ok
  have low := rare _ ok
  obtain ⟨actor, allowed, eq⟩ := ok
  rw [← eq] at read low ⊢
  exact flex_family (B := actor) T dual (PolyBound.const M) pq ph pa fixed tiny room valid
    parse read low games base allowed

theorem flex_all
    (rare : ∀ A, FlexClass X A → UniformSmall (magnitude
      (Sample.densityLoss C (fun _ _ ↦ all M) (Sample.unrestricted _) hh K e
        (fun z ↦ Derived.transform (enc z) (decode z)) S A a)))
    (games : DerivedTests S len (FlexPair (Advice.search (compact T) (unrestrictedReaders _))
      (unconditional _) X h) X.unit enc) (base : X.base enc fill pad) :
    let D := Derived.family M q h hh K e S enc decode
    let classOf := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure classOf ∧ ∀ B, classOf B →
      (Derived.executions M q h hh K e enc decode B).Correct D.law ∧ UniformSmall (D.excess B) := by
  refine flex_secure T dual pq ph pa fixed tiny room parse (check_all _ _) ?_
    (fun A ok ↦ (Sample.rare_all ..).mpr (rare A ok)) games base
  intro A _ z _ _ t
  change Public.Reads (fun a c ↦ all M a c = true) _
  simpa only [all, eq_self] using Public.Reads.all (A z t)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
