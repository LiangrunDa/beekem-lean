module

public import Proofs.BeeKEM.Security.CommonRouteBase
public import Proofs.BeeKEM.Security.CommonCostProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Cost (Tick)
open IdealSecret
open Compile (Checker perform perform_value perform_steps)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)

variable {P : Suite} {X σ : Type} {m q h k n u p v r : Nat}

structure Parts (F : X → Component m q) where
  build : X → Tick (Mask m q)
  correct : ∀ i, (build i).value = (F i).mask
  check : ∀ i, Checker (F i).test

def Parts.Within {F : X → Component m q} (V : Parts F) (p v : Nat) :=
  (∀ i, (V.build i).steps ≤ p) ∧ ∀ i, (V.check i).Within q v

def ignoreTag (pick : RawPick P m q h X) : FlexPick P m q h X :=
  fun j pool x _ ↦ pick j pool x

structure Picker (pick : FlexPick P m q h X) where
  run : Slot q → (Index m q h → P.PK) → Draw P m q h → P.PK → Tick X
  correct : ∀ j ps x y, (run j ps x y).value = pick j ps x y

def Picker.Within {pick : FlexPick P m q h X} (U : Picker pick) (r : Nat) :=
  ∀ j ps x y, (U.run j ps x y).steps ≤ r

def rawPicker {pick : RawPick P m q h X}
    (run : Slot q → (Index m q h → P.PK) → Draw P m q h → Tick X)
    (ok : ∀ j ps x, (run j ps x).value = pick j ps x) :
    Picker (ignoreTag pick) :=
  ⟨fun j ps x _ ↦ run j ps x, fun j ps x _ ↦ ok j ps x⟩

variable {F : X → Component m q} {pick : FlexPick P m q h X}
    (V : Parts F) (U : Picker pick) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Tagged P m n q σ) (pad : Bits n) (j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (a : Fin h → Bits n)

def dispatch : Tick Bool :=
  let i := U.run j pool w.1.1.1 aux
  let d := V.build i.value
  if d.value.row j then
    let c := { F i.value with mask := d.value }
    let out := perform c (V.check i.value) hh g fill k A pad j b pool w aux vs a
    ⟨out.value,i.steps + d.steps + out.steps + 7⟩
  else ⟨false,i.steps + d.steps + 7⟩

theorem dispatch_value :
    (dispatch V U hh g fill k A pad j b pool w aux vs a).value =
      let i := pick j pool w.1.1.1 aux
      if (F i).mask.row j then
        observe (F i) hh g fill k pad j b pool w
          (select A (Function.update (Derived.tags w.1.1.1) j aux)) vs a
      else false := by
  simp only [dispatch, U.correct, V.correct]
  split
  · rw [perform_value]
    simp_all only [U.correct,V.correct,↓reduceIte]
  · rfl

theorem idle (off : (F (pick j pool w.1.1.1 aux)).mask.row j = false) :
    (dispatch V U hh g fill k A pad j b pool w aux vs a).steps =
      (U.run j pool w.1.1.1 aux).steps + (V.build (pick j pool w.1.1.1 aux)).steps + 7 := by
  simp only [dispatch, U.correct, V.correct, off, Bool.false_eq_true, ↓reduceIte]

def price (q h N p v r u : Nat) := r + p + Compile.bound q h N v u + 7

theorem dispatch_steps (part : V.Within p v) (choose : U.Within r)
    (player : Select.Meter.Actor.Fits A u) :
    (dispatch V U hh g fill k A pad j b pool w aux vs a).steps ≤
      price q h (count m q h) p v r u := by
  have first := Nat.add_le_add (choose j pool w.1.1.1 aux)
    (part.1 (U.run j pool w.1.1.1 aux).value)
  simp only [dispatch,price]
  split
  · apply Nat.add_le_add_right _ 7
    exact Nat.add_le_add first (perform_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (part.2 _) player)
  · exact Nat.add_le_add_right (first.trans (Nat.le_add_right _ _)) 7

theorem price_poly {q h N p v r u : Nat → Nat}
    (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pv : PolyBound v) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (h z) (N z) (p z) (v z) (r z) (u z)) :=
  ((pr.add pp).add (Compile.bound_poly pq ph pn pv pu)).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
