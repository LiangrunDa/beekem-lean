module

public import Proofs.BeeKEM.Security.PhaseLearningTwo
public import Proofs.BeeKEM.Security.CostBase
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two.Meter

open Cost (Tick scanBound scan_poly every every_steps)

variable {α : Type} {n p : Nat}

def fill (f : Fin n → Tick α) : Tick (Vector α n) :=
  let data := Vector.ofFn f
  ⟨data.map Tick.value,(data.toList.map Tick.steps).sum+8*n+2⟩

theorem fill_value (f : Fin n → Tick α) :
    (fill f).value = Vector.ofFn (fun i ↦ (f i).value) := by
  ext i
  simp [fill]

theorem fill_exact (f : Fin n → Tick α) :
    (fill f).steps = (∑ i, (f i).steps)+8*n+2 := by
  simp [fill,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def fillCost (n p : Nat) := n*p+8*n+2

theorem fill_steps {f : Fin n → Tick α} (bound : ∀ i, (f i).steps ≤ p) :
    (fill f).steps ≤ fillCost n p := by
  rw [fill_exact,fillCost]
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add_right _ (8*n)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ bound i)

theorem fill_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ fillCost (n z) (p z)) :=
  ((pn.mul pp).add ((PolyBound.const 8).mul pn)).add (PolyBound.const 2)

abbrev Matrix (n : Nat) := Vector (Vector Bool n) n

def read (G : Matrix n) (a b : Fin n) := G[a.val][b.val]

variable (E : Fin n → Fin n → Tick Bool)

def graph : Tick (Matrix n) := fill fun a ↦ fill (E a)

theorem graph_value : read (graph E).value = fun a b ↦ (E a b).value := by
  funext a b
  simp [graph,read,fill_value]

theorem graph_exact : (graph E).steps =
    (∑ a, ((∑ b, (E a b).steps)+8*n+2))+8*n+2 := by
  simp only [graph,fill_exact]

theorem graph_steps (edge : ∀ a b, (E a b).steps ≤ p) :
    (graph E).steps ≤ fillCost n (fillCost n p) :=
  fill_steps fun a ↦ fill_steps (edge a)

variable (G : Matrix n)

def seed : Tick (Table n) :=
  fill fun a ↦ fill fun b ↦ ⟨initial (read G) a b,7⟩

def step (T : Table n) (i : Fin n) : Tick (Table n) :=
  fill fun a ↦ fill fun b ↦ ⟨via T i a b,16⟩

def run : Nat → Tick (Table n)
  | 0 => seed G
  | d+1 =>
    let prev := run d
    if h : d < n then
      let new := step prev.value ⟨d,h⟩
      ⟨new.value,prev.steps+new.steps+4⟩
    else ⟨prev.value,prev.steps+2⟩

theorem run_value (d : Nat) : (run G d).value = build (read G) d := by
  induction d with
  | zero => simp only [run,seed,fill_value,build]
  | succ d ih =>
    by_cases h : d < n <;> simp only [run,h,↓reduceDIte,ih,step,fill_value,build]

def pathCost (n d : Nat) := fillCost n (fillCost n 7) + d*(fillCost n (fillCost n 16)+4)

theorem run_steps (d : Nat) : (run G d).steps ≤ pathCost n d := by
  induction d with
  | zero =>
    rw [pathCost,Nat.zero_mul,Nat.add_zero]
    apply fill_steps
    intro a
    apply fill_steps
    exact fun b ↦ le_rfl
  | succ d ih =>
    rw [pathCost,Nat.succ_mul d,← Nat.add_assoc,← Nat.add_assoc]
    rw [run]
    split
    · apply Nat.add_le_add_right _ 4
      apply Nat.add_le_add ih
      apply fill_steps
      intro a
      apply fill_steps
      exact fun b ↦ le_rfl
    exact Nat.add_le_add (ih.trans (Nat.le_add_right _ _)) (by decide : 2 ≤ 4)

def root (T : Table n) (v : Fin n) : List (Fin n) → Tick (Option (Fin n))
  | [] => ⟨none,1⟩
  | x :: xs =>
    if (mark T x v).isSome then ⟨some x,6⟩ else
      let rest := root T v xs
      ⟨rest.value,rest.steps+6⟩

theorem root_value (T : Table n) (v : Fin n) (xs : List (Fin n)) :
    (root T v xs).value = xs.find? fun x ↦ (mark T x v).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [root,List.find?_cons]
    split <;> simp_all

theorem root_steps (T : Table n) (v : Fin n) (xs : List (Fin n)) :
    (root T v xs).steps ≤ 6*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [root,List.length_cons]
    split <;> dsimp only <;> omega

def paint (T : Table n) : Tick (Vector (Fin 2) n) :=
  fill fun v ↦
    let r := root T v (List.finRange n)
    let a := r.value.getD v
    ⟨if (mark T a v).getD false then 1 else 0,r.steps+3*n+8⟩

theorem paint_value (T : Table n) : (paint T).value = Vector.ofFn (bit T) := by
  simp only [paint,fill_value,root_value]
  rfl

def paintCost (n : Nat) := fillCost n (6*n+1+3*n+8)

theorem paint_steps (T : Table n) : (paint T).steps ≤ paintCost n := by
  apply fill_steps
  intro v
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add_right _ (3*n)
  simpa using root_steps T v (List.finRange n)

def solve : Tick (Vector (Fin 2) n) :=
  let a := graph E
  let paths := run a.value n
  let c := paint paths.value
  ⟨c.value,a.steps+paths.steps+c.steps+4⟩

theorem solve_value : (solve E).value = Vector.ofFn (color n (fun a b ↦ (E a b).value)) := by
  simp only [solve,paint_value,run_value,graph_value,color]

def price (n p : Nat) := fillCost n (fillCost n p)+pathCost n n+paintCost n+4

theorem solve_steps (edge : ∀ a b, (E a b).steps ≤ p) : (solve E).steps ≤ price n p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (graph_steps E edge)
    (run_steps _ _)) (paint_steps _)) 4

theorem price_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (n z) (p z)) :=
  let four := PolyBound.const 4
  let stage := (fill_poly pn (fill_poly pn (PolyBound.const 16))).add four
  let paths := (fill_poly pn (fill_poly pn (PolyBound.const 7))).add (pn.mul stage)
  let visit := (((PolyBound.const 6).mul pn).add (PolyBound.const 1)).add
    ((PolyBound.const 3).mul pn)
  let out := fill_poly pn (visit.add (PolyBound.const 8))
  (((fill_poly pn (fill_poly pn pp)).add paths).add out).add four

theorem price_eq (n p : Nat) :
    price n p = n^2*p + 24*n^3 + 42*n^2 + 43*n + 10 := by
  unfold price paintCost pathCost fillCost
  ring

variable {edge : Fin n → Fin n → Bool}

theorem solve_eq (correct : ∀ a b, (E a b).value = edge a b) :
    (solve E).value = Vector.ofFn (color n edge) := by
  simp only [solve_value,correct]

theorem solve_proper (correct : ∀ a b, (E a b).value = edge a b)
    (symm : ∀ a b, edge a b = edge b a)
    (existsC : ∃ c : Fin n → Fin 2, ∀ a b, edge a b = true → c a ≠ c b)
    (a b : Fin n) (hit : edge a b = true) :
    (solve E).value[a.val] ≠ (solve E).value[b.val] := by
  rw [solve_eq E correct,Vector.getElem_ofFn,Vector.getElem_ofFn]
  exact proper symm existsC a b hit

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two.Meter
