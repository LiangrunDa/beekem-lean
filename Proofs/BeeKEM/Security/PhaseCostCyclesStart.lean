module

public import Proofs.BeeKEM.Security.PhaseRepeatedPlayer
public import Proofs.BeeKEM.Security.PhaseCostFrozenMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter

open IdealSecret
open Cost (Tick)
open Wide.Select.Meter (Actor)

open Growing Live.Wave

variable {U : Type} (a b : U) (c : Nat)

def distribute : List U → List (Request U) → Tick (List (Request U))
  | [], tail => ⟨tail,1⟩
  | x :: xs, tail =>
    let r := distribute xs tail
    ⟨.deliver a c x :: r.value,r.steps+4⟩

theorem distribute_value (xs : List U) (tail : List (Request U)) :
    (distribute a c xs tail).value = sendTo a c xs ++ tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distribute,ih,sendTo,List.map_cons,List.cons_append]

theorem distribute_steps (xs : List U) (tail : List (Request U)) :
    (distribute a c xs tail).steps = 4*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distribute,ih,List.length_cons]
    omega

def collect : List U → List (Request U) → Tick (List (Request U))
  | [], tail => ⟨beginAt a b ++ tail,30⟩
  | y :: ys, tail =>
    let l := ys.length
    let x := distribute a (l+5) (y :: b :: ys) tail
    let r := collect ys (.add a y :: x.value)
    ⟨r.value,r.steps+x.steps+2*l+9⟩

theorem collect_value (xs : List U) (tail : List (Request U)) :
    (collect a b xs tail).value = Growing.setup a b xs ++ tail := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect,ih,distribute_value,Growing.setup,added,List.append_assoc,List.cons_append]

def queueCost (l : Nat) := 4*l*l+20*l+30

theorem collect_steps (xs : List U) (tail : List (Request U)) :
    (collect a b xs tail).steps ≤ queueCost xs.length := by
  induction xs generalizing tail with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [collect,distribute_steps,List.length_cons]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (ih _) _) _) _) ?_
    unfold queueCost
    nlinarith

def opening (xs : List U) : Tick (List (Request U) × Nat) :=
  let l := xs.length
  let r := distribute b 1 (a :: xs) []
  let s := distribute a (l+5) (b :: xs) r.value
  let t := collect a b xs (pair a b (l+4) ++ s.value)
  ⟨(t.value,l+6),t.steps+s.steps+r.steps+2*l+24⟩

theorem opening_value (xs : List U) :
    (opening a b xs).value = (firstPhase a b xs,xs.length+6) := by
  simp only [opening,collect_value,distribute_value,List.append_nil,firstPhase,exchange,
    List.append_assoc]

def cost (l : Nat) := queueCost l+10*l+34

theorem opening_steps (xs : List U) : (opening a b xs).steps ≤ cost xs.length := by
  simp only [opening,distribute_steps,List.length_cons]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (collect_steps a b xs _) _) _) _) _) ?_
  unfold cost
  omega

theorem cost_poly {l : Nat → Nat} (pl : PolyBound l) : PolyBound (fun z ↦ cost (l z)) :=
  let qs := ((((PolyBound.const 4).mul pl).mul pl).add
    ((PolyBound.const 20).mul pl)).add (PolyBound.const 30)
  (qs.add ((PolyBound.const 10).mul pl)).add (PolyBound.const 34)

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter
