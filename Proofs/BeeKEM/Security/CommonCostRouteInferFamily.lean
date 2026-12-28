module

public import Proofs.BeeKEM.Security.CommonCostRouteInferTree
public import Proofs.BeeKEM.Security.CommonCostSubclass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles.Unmarked

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Select.Meter.Actor (tagged)

abbrev Code (m bits q : Nat → Nat) := ∀ z, Input (m z) (bits z) (q z)

variable {P : Nat → Suite} {m q h bits unit : Nat → Nat} (p : Code m bits q)

def trees : Forest m q := fun z ↦ shape (p z)

def size : Nat → Nat := fun z ↦ (p z).nodes

structure Valid : Prop where
  small : PolyBound (size p)
  accepted : ∀ z, accepts (p z) = true

theorem poly (ok : Valid p) : PolyBound (sizeAt (trees p)) := by
  have eq : sizeAt (trees p) = size p := funext fun z ↦ size_eq (p z)
  exact eq ▸ ok.small

theorem preprocessing_bound (pm : PolyBound m) (pq : PolyBound q) (ok : Valid p) :
    ∃ time, PolyBound time ∧ ∀ z, (derive (p z)).steps ≤ time z :=
  ⟨_, ok.small.mul (preprocessing_poly pm pq),fun z ↦ derive_steps (p z)⟩

def assignment (ok : Valid p) : Assign (trees p) bits :=
  fun z ↦ approved (p z) (ok.accepted z)

def strategies (P : Nat → Suite) : Derived.Actors P bits m q :=
  fun z y ↦ (Lottery.Script.code (Dispatch.value y (p z)) (some y)).player (q z+1)

theorem eq_strategy (ok : Valid p) :
    tagged (actors (trees p) P (assignment p ok)) = strategies p P :=
  funext fun z ↦ funext fun y ↦ apply_value (p z) y

def recognized (A : Derived.Actors P bits m q) :=
  ∃ code : Code m bits q, Valid code ∧ strategies code P = A

def certificate (m q h : Nat → Nat) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (pu : PolyBound unit) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ 1 * budget q z) :=
  fun D V ↦ ∃ R : Forest m q, PolyBound (sizeAt R) ∧
    FlexCert (HeaderTable.menuCode (menus R) P) (HeaderTable.choose (menus R) P h)
      (policy R P enc fill pad pu) D V

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev Tests (m q h : Nat → Nat) (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pu : PolyBound unit) :=
  Compile.DerivedTests S len (certificate m q h enc fill pad pu) unit enc

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat} {pu : PolyBound unit}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem restrict (tests : Tests m q h S len enc fill pad pu) (ok : Valid p) :
    Games (trees p) h S len enc fill pad pu :=
  tests.restrict (fun _ _ cert ↦ ⟨trees p,poly p ok,cert⟩)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include parse v pq fixed small

theorem main (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (tests : Tests m q h S len enc fill pad pu) (ok : Valid p) :
    UniformSmall (Derived.advantage m q h hh K e S (strategies p P) enc decode) ∧
      Derived.Reliable m q h hh K e S (strategies p P) enc decode := by
  rw [← eq_strategy p ok]
  exact Roles.main parse v pq fixed small pm ph (poly p ok) room
    (restrict p tests ok) (assignment p ok)

open Varying (height poly_height)

theorem secure {M : Nat} (tests : Tests (fun _ ↦ M) q (height q) S len enc fill pad pu) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let allowed := fun B ↦ recognized (Derived.actors B)
    D.Secure allowed ∧ ∀ B, allowed B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
        UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨code,ok,eq⟩
  rw [← eq]
  exact main code parse v pq fixed small (PolyBound.const M) (poly_height pq)
    (fun _ ↦ Nat.lt_succ_self _) tests ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles.Unmarked
