module

public import Proofs.BeeKEM.Security.CommonIntervalGridRun
public import Proofs.BeeKEM.Security.CommonIntervalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open Compile (Catalog Schedule Readers ReadTime OriginalGames DerivedGames)
open Compile.TemplateCode (Templates)

variable {P : Nat → Suite} {bits m q h d L w p : Nat → Nat} {σ : Nat → Type}
    {F : Templates m q L w} {use : Schedule m} {U : Readers use}

abbrev Tables (w d : Nat → Nat) := ∀ z, Table (w z) (d z)

theorem exists_tables (w d : Nat → Nat) : Nonempty (Tables w d) :=
  ⟨fun z ↦ Classical.choice (exists_table (w z) (d z))⟩

def length (L w d : Nat → Nat) := fun z ↦ width (L z) (w z) (d z)

theorem length_poly (pl : PolyBound L) (pw : PolyBound w) (pd : Cover.Logarithmic d) :
    PolyBound (length L w d) :=
  (pl.mul ((Cover.log_iff.mp pd).mul (((PolyBound.const 2).mul pw).add
    (PolyBound.const 1)))).add (PolyBound.const 1)

def catalog (F : Templates m q L w) (T : Tables w d) : Catalog m q (length L w d) :=
  fun z k ↦ menu (F z k) (T z)

def engine (F : Templates m q L w) (T : Tables w d) (U : Readers use) :=
  Submenu.Advice.search (catalog F T) U

theorem table_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pw : PolyBound w) (pd : Cover.Logarithmic d) :
    PolyBound (Submenu.Advice.bits m q (length L w d)) :=
  Submenu.Advice.bits_poly pm pq (length_poly pl pw pd)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

variable (T : Tables w d) (dual : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pw : PolyBound w) (pd : Cover.Logarithmic d)
    (fixed : Dual.Fixed S ε) (tiny : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z) (pp : PolyBound p) (access : ReadTime U p)

include dual pm pq ph pl pw pd fixed tiny room pp access

theorem raw_family {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (Sample.accesses (use z k)) (originals q A z))
    (runs : ∀ z k, 1 ≤ k → Runs (F z k) (d z) (hh z) (K z) (e z) Data.unchanged (S z)
      (fun _ ↦ originals q A z) k (use z k))
    (games : OriginalGames (h := h) S len (engine F T U) X e)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  have result := Compile.raw_menu (hh := hh) (A := A) (X := X) (fill := fill) (pad := pad)
    dual pm pq ph (length_poly pl pw pd) fixed tiny room (Submenu.Advice.build_poly pm pq) pp
    (Submenu.Advice.time (catalog F T)) access reads games base actor
  exact ⟨result.1.mpr (Interval.uniform_of_zero fun z k ok ↦ (runs z k ok).gap (T z)), result.2⟩

theorem flex_family {X : FlexPolicy P bits m q σ} {B : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (Sample.accesses (use z k)) (tagged B z t))
    (runs : ∀ z k, 1 ≤ k → Runs (F z k) (d z) (hh z) (K z) (e z)
      (Derived.transform (enc z) (decode z)) (S z) (tagged B z) k (use z k))
    (games : DerivedGames (h := h) S len (engine F T U) X enc)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  have result := Compile.flex_menu (hh := hh) (A := B) (X := X) (enc := enc)
    (fill := fill) (pad := pad) dual pm pq ph (length_poly pl pw pd) fixed tiny room
    (Submenu.Advice.build_poly pm pq) pp (Submenu.Advice.time (catalog F T)) access
    parse reads games base actor
  exact ⟨result.1.mpr (Interval.uniform_of_zero fun z k ok ↦ (runs z k ok).gap (T z)), result.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grid
