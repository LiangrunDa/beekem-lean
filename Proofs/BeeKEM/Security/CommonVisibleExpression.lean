module

public import Proofs.BeeKEM.Security.CommonVisiblePicker

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Route.Meter (Dispatch)

abbrev Tests (P : Suite) (I : Type) := I → P.PK → Tick Bool

def Cheap {I : Type} (T : Tests P I) (u : Nat) : Prop := ∀ i x, (T i x).steps ≤ u

abbrev Expr (I V : Type) := Dispatch (Option (I × V)) Bool

namespace Expr

variable {I V : Type} {u s : Nat}
    (T : Tests P I) (x : V → P.PK)

def atom : Option (I × V) → Tick Bool
  | none => ⟨false,1⟩
  | some (i,v) => let out := T i (x v); ⟨out.value,out.steps+8⟩

theorem atom_bound (ok : Cheap T u) (a : Option (I × V)) : (atom T x a).steps ≤ u+8 := by
  rcases a with _ | ⟨i,v⟩
  · exact Nat.succ_le_of_lt (by omega)
  · exact Nat.add_le_add_right (ok i _) _

def value (e : Expr I V) : Bool := Dispatch.value (fun a ↦ (atom T x a).value) e

def run : Expr I V → Tick Bool
  | .emit b => ⟨b,1⟩
  | .same i j yes no =>
    let a := atom T x i
    let b := atom T x j
    let res := if a.value = b.value then run yes else run no
    ⟨res.value,a.steps + b.steps + res.steps + 5⟩

theorem correct (e : Expr I V) : (run T x e).value = value T x e := by
  induction e with
  | emit => rfl
  | same i j yes no ih it =>
    rw [run,value,Dispatch.value]
    dsimp only
    split
    · exact ih
    · exact it

def unit (u : Nat) := (u+8)+(u+8)+5

theorem depth_steps (ok : Cheap T u) (e : Expr I V) :
    (run T x e).steps ≤ unit u * e.depth := by
  induction e with
  | emit =>
    simp only [run, Dispatch.depth, mul_one, unit]
    omega
  | same i j yes no ih it =>
    have left := ih.trans (Nat.mul_le_mul_left (unit u) (le_max_left _ no.depth))
    have right := it.trans (Nat.mul_le_mul_left (unit u) (le_max_right yes.depth _))
    have a := atom_bound T x ok i
    have b := atom_bound T x ok j
    simp only [run, Dispatch.depth, Nat.mul_add, mul_one]
    unfold unit at *
    split <;> omega

theorem run_steps (ok : Cheap T u) (e : Expr I V) (small : e.nodes ≤ s) :
    (run T x e).steps ≤ unit u * s :=
  (depth_steps T x ok e).trans (Nat.mul_le_mul_left _ (e.depth_le.trans small))

end Expr

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
