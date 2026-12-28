module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedSearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Pack.Meter (Locator)

variable {P : Suite} {σ : Type} {m q h B n p u r : Nat}
    {D : Policy P m q h B} {F : Policy.Family P m q h B}

abbrev Builder (F : Policy.Family P m q h B) := ∀ t, Tick (Routine (F t))

namespace Builder

variable (V : Builder F)

def Within (p : Nat) : Prop :=
  ∀ t, (V t).steps ≤ p ∧ (V t).value.Within p

def constant (U : Routine D) : Builder (fun _ ↦ D) := fun _ ↦ ⟨U,0⟩

theorem constant_within {U : Routine D} (cheap : U.Within p) : Within (constant U) p :=
  fun _ ↦ ⟨Nat.zero_le _,cheap⟩

variable (F : Policy.Family P m q h B)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (T : Derived.Tagged P n m q) (pad : Bits n)
    (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h)

theorem guess_eq (d : Nat) :
    (Policy.search (fun _ ↦ F v.tags) hh g fill k T pad).guess j b i v d =
      (Policy.search F hh g fill k T pad).guess j b i v d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Search.guess,Search.guess,ih]
    rfl

theorem solve_eq :
    (Policy.search (fun _ ↦ F v.tags) hh g fill k T pad).decoder.solve j b i v =
      (Policy.search F hh g fill k T pad).decoder.solve j b i v := by
  rw [Search.decoder,Search.decoder]
  simp only [guess_eq]
  rfl

theorem checked_eq (e : P.SK ↪ Bits n) :
    (Pack.checked e (Policy.search (fun _ ↦ F v.tags) hh g fill k T pad).decoder).solve j b i v =
      (Pack.checked e (Policy.search F hh g fill k T pad).decoder).solve j b i v := by
  simp only [Pack.checked,solve_eq]

end Builder

namespace Routine

variable (V : Routine D)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (e : P.SK ↪ Bits n)

def checked :
    Locator (Pack.checked e (Policy.search (fun _ ↦ D) hh g fill k (Actor.select A) pad).decoder) :=
  (V.locator hh g fill k A pad).checked e

def findCost (n m q h p u : Nat) := Locator.price n m q h (scanCost m q h p u)

theorem checked_within (limit : V.Within p) (active : Actor.Fits A u) :
    (V.checked hh g fill k A pad e).Within (findCost n m q h p u) :=
  Locator.checked_within e _ (V.locator_within hh g fill k A pad limit active)

theorem findCost_poly {n m q h p u : Nat → Nat} (pn : PolyBound n) (pm : PolyBound m)
    (pq : PolyBound q) (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ findCost (n z) (m z) (q z) (h z) (p z) (u z)) :=
  Locator.price_poly pn pm pq ph (scanCost_poly pm pq ph pp pu)

end Routine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
