module

public import Proofs.BeeKEM.Security.CommonCostRouteScriptCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Select.Meter.Actor (DerivedCode tagged)
open Lottery (FlexPolicy)

abbrev Forest (m q : Nat → Nat) := ∀ z, Tree (m z) (q z)

variable {P : Nat → Suite} {m q h bits unit : Nat → Nat} (R : Forest m q)

def sizeAt : Nat → Nat := fun z ↦ (R z).nodes

def menus : HeaderTable.Family m q (fun _ ↦ 1) (fun z ↦ sizeAt R z+1) :=
  fun z _ ↦ table (R z) le_rfl

abbrev Assign (bits : Nat → Nat) := ∀ z, Approved (R z) (bits z)

def actors (P : Nat → Suite) (a : Assign R bits) :
    DerivedCode P bits m q (Lottery.Script.States P m bits q) :=
  fun z ↦ actor (R z) (a z).val (P z)

def eligible (A : Derived.Actors P bits m q) : Prop :=
  ∃ a : Assign R bits, tagged (actors R P a) = A

def policy (P : Nat → Suite) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (pu : PolyBound unit) :
    FlexPolicy P bits m q (Lottery.Script.States P m bits q) where
  unit := unit
  poly := pu
  base a b c := a = enc ∧ b = fill ∧ c = pad
  player A := ∃ a : Assign R bits, actors R P a = A

theorem allowed (P : Nat → Suite) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (pu : PolyBound unit)
    (a : Assign R bits) (pq : PolyBound q) (ps : PolyBound (sizeAt R)) :
    FlexPolicy.Allowed (policy R P enc fill pad pu) (actors R P a) :=
  ⟨⟨a,rfl⟩,_,bill_poly pq ps,fun z ↦ actor_fits (R z) (a z).val (P z) le_rfl⟩

theorem checked (a : Assign R bits) (pq : PolyBound q) (ps : PolyBound (sizeAt R)) :
    ∃ time, PolyBound time ∧ ∀ z, (certify (R z) (a z).val).steps ≤ time z :=
  ⟨_,(audit_poly pq ps).add (PolyBound.const 2), fun z ↦ certify_steps (R z) (a z).val⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem complete (a : Assign R bits) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (g : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) :
    Complete (HeaderTable.routes P m q h) (HeaderTable.casesAt (menus R) P)
      hh K e S g (tagged (actors R P a)) :=
  fun z k _ ↦ full (k := k) (R z) (a z).val (hh z) (K z) (e z) (S z) (g z)
    le_rfl (a z).property

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

abbrev Games (h : Nat → Nat) (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pu : PolyBound unit) :=
  Compile.DerivedTests S len
    (FlexCert (HeaderTable.menuCode (menus R) P) (HeaderTable.choose (menus R) P h)
      (policy R P enc fill pad pu)) unit enc

variable {R} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat} {pu : PolyBound unit}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include parse v pq fixed small

theorem main (pm : PolyBound m) (ph : PolyBound h) (ps : PolyBound (sizeAt R))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : Games R h S len enc fill pad pu) (a : Assign R bits) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged (actors R P a)) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged (actors R P a)) enc decode :=
  HeaderTable.secure v pm pq ph (PolyBound.const 1) (ps.add (PolyBound.const 1)) fixed small room
    parse (menus R) games ⟨rfl,rfl,rfl⟩ (allowed R P enc fill pad pu a pq ps)
    (complete R a hh K e S _)

open Varying (height poly_height)

theorem secure {M : Nat} {F : Forest (fun _ ↦ M) q}
    (ps : PolyBound (sizeAt F)) (games : Games F (height q) S len enc fill pad pu) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let allowed := fun B ↦ eligible F (Derived.actors B)
    D.Secure allowed ∧ ∀ B, allowed B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
        UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨a,eq⟩
  rw [← eq]
  exact main (pu := pu) (hh := Varying.positive q) parse v pq fixed small
    (PolyBound.const M) (poly_height pq) ps (fun _ ↦ Nat.lt_succ_self _) games a

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles
