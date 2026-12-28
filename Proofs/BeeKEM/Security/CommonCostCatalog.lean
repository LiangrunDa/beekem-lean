module

public import Proofs.BeeKEM.Security.CommonCostEndpoint
public import Proofs.BeeKEM.Security.CommonCostMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory IdealSecret Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open Residual (magnitude rawPart flexPart)
open scoped ENNReal

abbrev Catalog (m q L : Nat → Nat) := ∀ z, Nat → Menu (m z) (q z) (L z)
abbrev Schedule (m : Nat → Nat) := ∀ z, Nat → Access (m z)

variable {m q L b p : Nat → Nat} (C : Catalog m q L) (use : Schedule m)

def series : Series m q L (fun _ ↦ 1) := fun z k ↦ (C z k).design k (use z k)

abbrev Builders := ∀ z k, Source (C z k)
abbrev Readers := ∀ z k, AccessCode (use z k)

def unrestrictedReaders (m : Nat → Nat) : Readers (fun z _ ↦ all (m z)) :=
  fun z _ ↦ unrestricted (m z)

variable {C use} (V : Builders C) (U : Readers use)

def BuildTime (b : Nat → Nat) := ∀ z k, 1 ≤ k → (V z k).Within (b z)
def ReadTime (p : Nat → Nat) := ∀ z k, 1 ≤ k → (U z k).Within (p z)

theorem read_all (m : Nat → Nat) :
    ReadTime (unrestrictedReaders m) (fun _ ↦ 1) :=
  fun _ _ _ ↦ AccessCode.unrestricted_within

def search : Engine (series C use) := fun z k ↦ (V z k).program (U z k) k

def price (m q L b p : Nat → Nat) :=
  fun z ↦ Source.price (m z) (q z) (L z) (b z) (p z)

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) : PolyBound (price m q L b p) :=
  Source.price_poly pm pq pl pb pp

theorem bounded (build : BuildTime V b) (access : ReadTime U p) :
    Engine.Bounded (search V U) (price m q L b p) :=
  fun z k pos ↦ (V z k).within (U z k) k (build z k pos) (access z k pos)

variable {P : Nat → Suite} {bits h : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

variable {V U} (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pb : PolyBound b) (pp : PolyBound p) (build : BuildTime V b) (access : ReadTime U p)

include v pm pq ph pl fixed small room pb pp build access

theorem raw_menu {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}
    (reads : ∀ z k, 1 ≤ k → Public.Reads (fun a c ↦ use z k a c = true) (originals q A z))
    (games : OriginalGames (h := h) S len (search V U) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (rawPart q (rules (series C use)) hh K e S (originals q A)))) ∧
    Reliable m q h hh K e S (originals q A) :=
  raw (J := series C use) (A := A) (X := X) (V := search V U)
    v pm pq ph pl.clog_two pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (Nat.one_mul _).symm)
    fixed small room (fun z k pos ↦ ⟨_,(C z k).sound k (use z k),reads z k pos⟩)
    (price_poly pm pq pl pb pp) (bounded V U build access) games base actor

theorem flex_menu {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (fun a c ↦ use z k a c = true) (tagged A z t))
    (games : DerivedGames (h := h) S len (search V U) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (flexPart (rules (series C use)) hh K e S (tagged A) enc decode))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  flex (J := series C use) (A := A) (X := X) (V := search V U)
    parse v pm pq ph pl.clog_two pl (fun _ ↦ Nat.succ_pos _) (fun _ ↦ (Nat.one_mul _).symm)
    fixed small room (fun z k pos ↦ ⟨_,(C z k).sound k (use z k),reads z k pos⟩)
    (price_poly pm pq pl pb pp) (bounded V U build access) games base actor

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
