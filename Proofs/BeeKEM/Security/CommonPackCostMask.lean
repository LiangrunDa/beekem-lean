module

public import Proofs.BeeKEM.Security.CommonPackCostLocator
public import Proofs.BeeKEM.Security.LotteryCostRetryDigits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open Cost (Tick)
open Cost.Path (table table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Search (Init Step)

open Neighborhood (Coord)
open Lottery.Retry (bits wire)
open Lottery.Retry.Compile (pack pack_value accumulate_steps)

variable {X : Type} {P : Suite} {n m q h B w u : Nat}

def binary (x : Fin w → Bool) : Tick (Fin (2^w)) :=
  let t := Lottery.Retry.Compile.pack fun j ↦ finTwoEquiv.symm (x j)
  ⟨t.value,t.steps+10*w+2⟩

theorem binary_value (x : Fin w → Bool) : (binary x).value = (bits w).symm x := by
  simp only [binary, pack_value]
  rfl

theorem binary_steps (x : Fin w → Bool) : (binary x).steps ≤ 18*w+4 := by
  simp only [binary,Lottery.Retry.Compile.pack,show ¬(2:Nat) = 1 by decide,↓reduceDIte,
    accumulate_steps,List.length_ofFn]
  omega

variable (e : Fin (2^w) ≃ (X → Bool)) (decode : Fin w → X)
    (same : ∀ x, (bits w).symm (x ∘ decode) = e.symm x)
    (start : Init X P n m q h B) (next : Step X P n m q h B) (d : Nat)

def collectBits : Gather (Search.grouped e start next d) where
  group _ _ r := ⟨(finProdFinEquiv.symm r : Fin B × Fin (2^w)).1,4⟩
  group_value _ _ _ := rfl
  read _ _ i a :=
    let x := binary (a ∘ decode)
    ⟨some (finProdFinEquiv (i,x.value)),x.steps+6⟩
  read_value _ _ _ a := by simp only [binary_value,same a,Search.grouped]

def readCost (w : Nat) := 18*w+4+6

theorem collectBits_within :
    (collectBits e decode same start next d).Within (readCost w) where
  group _ _ _ := by change 4 ≤ readCost w; unfold readCost; omega
  read _ _ _ _ := Nat.add_le_add_right (binary_steps _) 6

def small (q : Nat) : Layout (Slot q) (q+1) where
  address := id
  coordinate j := ⟨j,1⟩
  correct _ := rfl

def large (m q : Nat) : Layout (Coord m q) (m+1+(q+1)) where
  address := wire m q
  coordinate i := ⟨(wire m q).symm i,6⟩
  correct _ := Equiv.symm_apply_apply _ _

def cost (w u d : Nat) := bound w 6 u (readCost w) d

section Rows

variable {start : Init (Slot q) P n m q h B} {next : Step (Slot q) P n m q h B}
    (U : Cells start next)

def rows (d : Nat) : Locator (Search.rows start next d).decoder :=
  locate (small q) U (collectBits (Search.rowBits q) id (fun _ ↦ rfl) start next d)

theorem rows_within (cheap : U.Within u) (d : Nat) :
    (rows U d).Within (cost (q+1) u d) :=
  locate_within (R := Search.rows start next d) (small q) U
    (collectBits (Search.rowBits q) id (fun _ ↦ rfl) start next d)
    (fun _ ↦ by exact (by decide : 1 ≤ 6)) cheap
    (collectBits_within (Search.rowBits q) id (fun _ ↦ rfl) start next d)

end Rows

section Coords

variable {start : Init (Coord m q) P n m q h B} {next : Step (Coord m q) P n m q h B}
    (U : Cells start next)

theorem coord_value (x : Coord m q → Bool) :
    (bits _).symm (x ∘ (wire m q).symm) = (Search.coordBits m q).symm x := rfl

def coords (d : Nat) : Locator (Search.coords start next d).decoder :=
  locate (large m q) U (collectBits (Search.coordBits m q) (wire m q).symm coord_value start next d)

theorem coords_within (cheap : U.Within u) (d : Nat) :
    (coords U d).Within (cost (m+1+(q+1)) u d) :=
  locate_within (R := Search.coords start next d) (large m q) U
    (collectBits (Search.coordBits m q) (wire m q).symm coord_value start next d)
    (fun _ ↦ le_rfl) cheap
    (collectBits_within (Search.coordBits m q) (wire m q).symm coord_value start next d)

end Coords

theorem cost_poly {w u d : Nat → Nat} (pw : PolyBound w) (pu : PolyBound u)
    (pd : PolyBound d) : PolyBound (fun z ↦ cost (w z) (u z) (d z)) :=
  let read := (((PolyBound.const 18).mul pw).add (PolyBound.const 4)).add (PolyBound.const 6)
  bound_poly pw (PolyBound.const 6) pu read pd

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
