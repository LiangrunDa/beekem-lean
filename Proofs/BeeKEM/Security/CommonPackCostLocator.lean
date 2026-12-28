module

public import Proofs.BeeKEM.Security.CommonPackMask
public import Proofs.BeeKEM.Security.SelectCostLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open Cost (Tick)
open Cost.Path (table table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Search (Init Step)

variable {X : Type} {P : Suite} {n m q h L B w p u a : Nat}

structure Locator (R : Decoder P n m q h L B) where
  group : Slot q → Bool → Fin L → Tick (Fin B)
  solve : Slot q → Bool → Fin B → Input P n m q h → Tick (Option (Fin L))
  group_value : ∀ j b r, (group j b r).value = R.group j b r
  solve_value : ∀ j b i v, (solve j b i v).value = R.solve j b i v

structure Locator.Within {R : Decoder P n m q h L B} (C : Locator R) (p : Nat) : Prop where
  group : ∀ j b r, (C.group j b r).steps ≤ p
  solve : ∀ j b i v, (C.solve j b i v).steps ≤ p

structure Cells (start : Init X P n m q h B) (next : Step X P n m q h B) where
  first : Slot q → Bool → Fin B → Input P n m q h → X → Tick Bool
  step : Slot q → Bool → Fin B → Input P n m q h → (X → Bool) → X → Tick Bool
  first_value : ∀ j b i v x, (first j b i v x).value = start j b i v x
  step_value : ∀ j b i v t x, (step j b i v t x).value = next j b i v t x

structure Cells.Within {start : Init X P n m q h B} {next : Step X P n m q h B}
    (U : Cells start next) (u : Nat) : Prop where
  first : ∀ j b i v x, (U.first j b i v x).steps ≤ u
  step : ∀ j b i v t x, (U.step j b i v t x).steps ≤ u

structure Layout (X : Type) (w : Nat) where
  address : X → Fin w
  coordinate : Fin w → Tick X
  correct : ∀ x, (coordinate (address x)).value = x

namespace Layout

variable (E : Layout X w)

def Within (a : Nat) := ∀ i, (E.coordinate i).steps ≤ a

def cache (f : X → Tick Bool) : Tick (X → Bool) :=
  let t := Cost.Path.table fun i ↦
    let x := E.coordinate i
    let z := f x.value
    ⟨z.value,x.steps+z.steps+3⟩
  ⟨t.value ∘ E.address,t.steps+2⟩

theorem cache_value (f : X → Tick Bool) : (E.cache f).value = fun x ↦ (f x).value := by
  funext x
  simp only [cache,table_value,Function.comp_apply,E.correct]

def price (w a p : Nat) := fillBound w (a+p+3)+2

theorem cache_steps (index : E.Within a) {f : X → Tick Bool} (cheap : ∀ x, (f x).steps ≤ p) :
    (E.cache f).steps ≤ price w a p :=
  Nat.add_le_add_right (table_steps fun i ↦
    Nat.add_le_add_right (Nat.add_le_add (index i) (cheap (E.coordinate i).value)) 3) 2

end Layout

structure Gather (R : Search X P n m q h L B) where
  group : Slot q → Bool → Fin L → Tick (Fin B)
  read : Slot q → Bool → Fin B → (X → Bool) → Tick (Option (Fin L))
  group_value : ∀ j b r, (group j b r).value = R.group j b r
  read_value : ∀ j b i t, (read j b i t).value = R.gather j b i t

structure Gather.Within {R : Search X P n m q h L B} (C : Gather R) (p : Nat) : Prop where
  group : ∀ j b r, (C.group j b r).steps ≤ p
  read : ∀ j b i t, (C.read j b i t).steps ≤ p

variable {R : Search X P n m q h L B} (E : Layout X w) (U : Cells R.start R.next)
    (C : Gather R) (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h)

def iterate : Nat → Tick (X → Bool)
  | 0 => E.cache (U.first j b i v)
  | t+1 =>
    let prev := iterate t
    let x := E.cache (U.step j b i v prev.value)
    ⟨x.value,prev.steps+x.steps+4⟩

theorem iterate_value (d : Nat) :
    (iterate E U j b i v d).value = R.guess j b i v d := by
  induction d with
  | zero =>
    funext x
    simp only [iterate,Layout.cache_value,Cells.first_value,Search.guess]
  | succ d ih =>
    funext x
    simp only [iterate,Layout.cache_value,ih,Cells.step_value,Search.guess]

def roundCost (w a u d : Nat) := (d+1)*(Layout.price w a u+4)

theorem iterate_steps (index : E.Within a) (cheap : U.Within u) (d : Nat) :
    (iterate E U j b i v d).steps ≤ roundCost w a u d := by
  induction d with
  | zero =>
    rw [roundCost,zero_add,one_mul]
    exact (E.cache_steps index (cheap.first j b i v)).trans (Nat.le_add_right _ _)
  | succ d ih =>
    rw [roundCost,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add ih
      (E.cache_steps index (cheap.step j b i v _))) 4

def locate : Locator R.decoder where
  group := C.group
  group_value := C.group_value
  solve j b i v :=
    let t := iterate E U j b i v R.steps
    let result := C.read j b i t.value
    ⟨result.value,t.steps+result.steps+4⟩
  solve_value j b i v := by
    simp only [iterate_value,C.read_value,Search.decoder]

def bound (w a u p d : Nat) := roundCost w a u d + p + 4

theorem locate_within (index : E.Within a) (cheap : U.Within u) (fast : C.Within p) :
    (locate E U C).Within (bound w a u p R.steps) where
  group j b r := (fast.group j b r).trans (by unfold bound; omega)
  solve j b i v := Nat.add_le_add_right (Nat.add_le_add
    (iterate_steps E U j b i v index cheap R.steps) (fast.read j b i _)) 4

theorem bound_poly {w a u p d : Nat → Nat} (pw : PolyBound w) (pa : PolyBound a)
    (pu : PolyBound u) (pp : PolyBound p) (pd : PolyBound d) :
    PolyBound (fun z ↦ bound (w z) (a z) (u z) (p z) (d z)) :=
  let four := PolyBound.const 4
  let cache := (fill_poly pw ((pa.add pu).add (PolyBound.const 3))).add (PolyBound.const 2)
  ((((pd.add (PolyBound.const 1)).mul (cache.add four)).add pp).add four)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
