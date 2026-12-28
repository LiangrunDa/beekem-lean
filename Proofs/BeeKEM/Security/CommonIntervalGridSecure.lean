module

public import Proofs.BeeKEM.Security.CommonIntervalGridFamily
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Compile (Schedule Readers ReadTime OriginalGames DerivedGames)
open Compile.TemplateCode (Templates)

variable {M : Nat} {bits q h d L w p : Nat → Nat} {F : Templates (fun _ ↦ M) q L w}
    {use : Schedule (fun _ ↦ M)} {U : Readers use}
    {P : Nat → Suite} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    (T : Tables w d) (dual : Dual.Consistent K S) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pw : PolyBound w) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (tiny : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z) (pp : PolyBound p) (access : ReadTime U p)

include dual pq ph pl pw pd fixed tiny room pp access

theorem raw_secure {X : RawPolicy P bits (fun _ ↦ M) σ}
    (reads : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Public.Reads (Sample.accesses (use z k)) (A z))
    (runs : ∀ A, RawClass X q A → ∀ z k, 1 ≤ k →
      Runs (F z k) (d z) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z) k (use z k))
    (games : OriginalGames (h := h) S len (engine F T U) X e) (base : X.base e fill pad) :
    let D := protocol q h hh K e S M
    D.experiment.Secure (RawClass X q) ∧ ∀ B, RawClass X q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  intro A ok
  have read := reads A ok
  have good := runs A ok
  obtain ⟨actor, allowed, rfl⟩ := ok
  exact raw_family (A := actor) T dual (PolyBound.const M) pq ph pl pw pd fixed tiny room
    pp access read good games base allowed

theorem flex_secure {X : FlexPolicy P bits (fun _ ↦ M) q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k → ∀ t,
      Public.Reads (Sample.accesses (use z k)) (A z t))
    (runs : ∀ A, FlexClass X A → ∀ z k, 1 ≤ k →
      Runs (F z k) (d z) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z))
        (S z) (A z) k (use z k))
    (games : DerivedGames (h := h) S len (engine F T U) X enc) (base : X.base enc fill pad) :
    let D := Derived.family M q h hh K e S enc decode
    let classOf := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure classOf ∧ ∀ B, classOf B →
      (Derived.executions M q h hh K e enc decode B).Correct D.law ∧ UniformSmall (D.excess B) := by
  apply Derived.secure_full
  intro B ok
  have read := reads _ ok
  have good := runs _ ok
  obtain ⟨actor, allowed, eq⟩ := ok
  rw [← eq] at read good ⊢
  exact flex_family (B := actor) T dual (PolyBound.const M) pq ph pl pw pd fixed tiny room
    pp access parse read good games base allowed

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid
