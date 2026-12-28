module

public import Proofs.BeeKEM.Security.CommonCostRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Cost (Tick)
open Cost.Path (table_steps table_value)
open Compile (Source)
open Select.Meter.Log (fillBound fill_poly)

inductive Choice (I : Type) where
  | emit (b : Bool)
  | same (i j : I) (yes no : Choice I)

namespace Choice

variable {I K : Type} [DecidableEq K]

def nodes : Choice I → Nat
  | .emit _ => 1
  | .same _ _ yes no => yes.nodes + no.nodes + 1

def depth : Choice I → Nat
  | .emit _ => 1
  | .same _ _ yes no => max yes.depth no.depth + 1

theorem depth_le (e : Choice I) : e.depth ≤ e.nodes := by
  induction e with
  | emit => exact le_rfl
  | same i j yes no a b =>
    exact Nat.succ_le_succ (max_le (a.trans (Nat.le_add_right _ _)) (b.trans (Nat.le_add_left _ _)))

def value (x : I → K) : Choice I → Bool
  | .emit b => b
  | .same i j yes no => if x i = x j then value x yes else value x no

def step (x : I → K) : Choice I → Tick Bool
  | .emit b => ⟨b,1⟩
  | .same i j yes no =>
    let y := if x i = x j then step x yes else step x no
    ⟨y.value,y.steps+6⟩

theorem step_value (x : I → K) (e : Choice I) : (step x e).value = value x e := by
  induction e with
  | emit => rfl
  | same i j yes no a b =>
    simp only [step, value]
    split <;> assumption

theorem step_price (x : I → K) (e : Choice I) : (step x e).steps ≤ 6 * e.depth := by
  induction e with
  | emit => exact Nat.le_succ_of_le (by decide : 1 ≤ 5)
  | same i j yes no a b =>
    simp only [step, depth, Nat.mul_add, Nat.mul_one]
    split
    · exact Nat.add_le_add_right (a.trans (Nat.mul_le_mul_left _ (le_max_left _ _))) 6
    · exact Nat.add_le_add_right (b.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) 6

end Choice

abbrev BitsCode (I : Type) (d s : Nat) := Vector {e : Choice I // e.nodes ≤ s} d

namespace BitsCode

variable {I K : Type} [DecidableEq K] {d s : Nat} (T : BitsCode I d s) (x : I → K)

def bit (j : Fin d) : Tick Bool :=
  let v := Choice.step x (T.get j).val
  ⟨v.value,v.steps+2⟩

def read (j : Fin d) : Bool := Choice.value x (T.get j).val

theorem bit_value (j : Fin d) : (bit T x j).value = read T x j :=
  Choice.step_value x _

def unit (s : Nat) := 6*s+2

theorem bit_steps (j : Fin d) : (bit T x j).steps ≤ unit s :=
  Nat.add_le_add_right ((Choice.step_price x (T.get j).val).trans
    (Nat.mul_le_mul_left _ ((Choice.depth_le _).trans (T.get j).property))) 2

def execute : Tick (Fin d → Bool) := Cost.Path.table (bit T x)

theorem execute_value : (execute T x).value = read T x := by
  rw [execute,table_value]
  exact funext (bit_value T x)

theorem execute_steps : (execute T x).steps ≤ fillBound d (unit s) :=
  table_steps (bit_steps T x)

theorem syntax_size : (∑ j : Fin d, (T.get j).val.nodes) ≤ d*s := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin d ↦ s)
    fun j _ ↦ (T.get j).property

theorem unit_poly {s : Nat → Nat} (ps : PolyBound s) :
    PolyBound (fun z ↦ unit (s z)) := ((PolyBound.const 6).mul ps).add (PolyBound.const 2)

theorem execute_poly {s d : Nat → Nat} (pd : PolyBound d) (ps : PolyBound s) :
    PolyBound (fun z ↦ fillBound (d z) (unit (s z))) := fill_poly pd (unit_poly ps)

end BitsCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
