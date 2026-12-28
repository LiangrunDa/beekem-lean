module

public import Proofs.BeeKEM.Security.CommonCostMixEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (Short RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Meter.Actor (originals tagged)
open Residual (magnitude)

variable {M : Nat} {q h a bits w : Nat → Nat} {C : Catalog (fun _ ↦ M) q w}
    {use : Schedule (fun _ ↦ M)} {r : Residual.Rules (fun _ ↦ M)}
    {V : Builders C} {U : Readers use} {R : Checks r}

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
    {pos : ∀ z, 0 < a z}
    (dual : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h) (pa : PolyBound a)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include dual pq ph pa fixed small room

section General

variable (cost : Prepared V U R) (eligible : Sample.Eligible r)

include cost eligible

theorem raw_secure {X : RawPolicy P bits (fun _ ↦ M) σ}
    (reads : ∀ A, RawPolicy.Allowed X q A → ∀ z k, 1 ≤ k →
      Public.Reads (Sample.accesses (use z k)) (originals q A z))
    (rare : ∀ A, RawPolicy.Allowed X q A →
      Sample.Rare C use r hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ originals q A z) a)
    (games : OriginalTests S len (RawPair (Sample.long pos) V U R X h) X.unit e)
    (base : X.base e fill pad) :
    let D := protocol q h hh K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  rintro _ ⟨A,ok,rfl⟩
  exact raw_rare (pos := pos) cost dual (PolyBound.const M) pq ph fixed small room eligible
    (reads A ok) pa (rare A ok) games base ok

theorem flex_secure {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ A, FlexPolicy.Allowed X A → ∀ z k, 1 ≤ k →
      ∀ t, Public.Reads (Sample.accesses (use z k)) (tagged A z t))
    (rare : ∀ A, FlexPolicy.Allowed X A → Sample.Rare C use r hh K e
      (fun z ↦ Derived.transform (enc z) (decode z)) S (tagged A) a)
    (games : DerivedTests S len (FlexPair (Sample.long pos) V U R X h) X.unit enc)
    (base : X.base enc fill pad) :
    let D := Derived.family M q h hh K e S enc decode
    let classOf := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure classOf ∧ ∀ B, classOf B →
      (Derived.executions M q h hh K e enc decode B).Correct D.law ∧ UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨A,ok,eq⟩
  rw [← eq]
  exact flex_rare (pos := pos) cost dual (PolyBound.const M) pq ph fixed small room eligible parse
    (reads A ok) pa (rare A ok) games base ok

end General

section All

variable (ready : Prepared V (unrestrictedReaders (fun _ ↦ M)) (unconditional (fun _ ↦ M)))

include ready

theorem raw_all {X : RawPolicy P bits (fun _ ↦ M) σ}
    (rare : ∀ A, RawPolicy.Allowed X q A →
      UniformSmall (magnitude (Sample.densityLoss C (fun _ _ ↦ all M)
        (Sample.unrestricted _) hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ originals q A z) a)))
    (games : OriginalTests S len (RawPair (Sample.long pos) V
      (unrestrictedReaders _) (unconditional _) X h) X.unit e)
    (base : X.base e fill pad) :
    let D := protocol q h hh K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  refine raw_secure (pos := pos) dual pq ph pa fixed small room ready Sample.unrestricted_eligible
    ?_ (fun A ok ↦ (Sample.rare_all _ _ _ _ _ _ _ _ a).mpr (rare A ok)) games base
  intro A _ z _ _
  change Public.Reads (fun a c ↦ all M a c = true) _
  simpa only [all,eq_self] using Public.Reads.all (originals q A z)

theorem flex_all {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (rare : ∀ A, FlexPolicy.Allowed X A →
      UniformSmall (magnitude (Sample.densityLoss C (fun _ _ ↦ all M)
        (Sample.unrestricted _) hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S (tagged A) a)))
    (games : DerivedTests S len (FlexPair (Sample.long pos) V
      (unrestrictedReaders _) (unconditional _) X h) X.unit enc)
    (base : X.base enc fill pad) :
    let D := Derived.family M q h hh K e S enc decode
    let classOf := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure classOf ∧ ∀ B, classOf B →
      (Derived.executions M q h hh K e enc decode B).Correct D.law ∧ UniformSmall (D.excess B) := by
  refine flex_secure (pos := pos) dual pq ph pa fixed small room ready Sample.unrestricted_eligible parse
    ?_ (fun A ok ↦ (Sample.rare_all _ _ _ _ _ _ _ _ a).mpr (rare A ok)) games base
  intro A _ z _ _ t
  change Public.Reads (fun a c ↦ all M a c = true) _
  simpa only [all,eq_self] using Public.Reads.all (tagged A z t)

end All

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
