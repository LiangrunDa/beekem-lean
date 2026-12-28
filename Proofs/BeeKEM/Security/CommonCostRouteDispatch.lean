module

public import Proofs.BeeKEM.Security.CommonCostRouteHeader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Cost (Tick)

inductive Dispatch (I X : Type) where
  | emit (out : X)
  | same (i j : I) (yes no : Dispatch I X)

namespace Dispatch

variable {I X K : Type} [DecidableEq K]

def nodes : Dispatch I X → Nat
  | .emit _ => 1
  | .same _ _ yes no => yes.nodes + no.nodes + 1

def depth : Dispatch I X → Nat
  | .emit _ => 1
  | .same _ _ yes no => max yes.depth no.depth + 1

theorem depth_le (e : Dispatch I X) : e.depth ≤ e.nodes := by
  induction e with
  | emit => exact le_rfl
  | same _ _ _ _ a b =>
    exact Nat.succ_le_succ (max_le (a.trans (Nat.le_add_right _ _)) (b.trans (Nat.le_add_left _ _)))

def value (x : I → K) : Dispatch I X → X
  | .emit b => b
  | .same i j yes no => if x i = x j then value x yes else value x no

def step (x : I → K) : Dispatch I X → Tick X
  | .emit b => ⟨b,1⟩
  | .same i j yes no =>
    let y := if x i = x j then step x yes else step x no
    ⟨y.value,y.steps+6⟩

theorem step_value (x : I → K) (e : Dispatch I X) : (step x e).value = value x e := by
  induction e with
  | emit => rfl
  | same _ _ _ _ a b =>
    simp only [step,value]
    split <;> assumption

theorem step_price (x : I → K) (e : Dispatch I X) : (step x e).steps ≤ 6 * e.depth := by
  induction e with
  | emit => exact (by decide : 1 ≤ 6)
  | same _ _ _ _ a b =>
    simp only [step,depth,Nat.mul_add,Nat.mul_one]
    split
    · exact Nat.add_le_add_right (a.trans (Nat.mul_le_mul_left _ (le_max_left _ _))) 6
    · exact Nat.add_le_add_right (b.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) 6

theorem within {s : Nat} (x : I → K) {e : Dispatch I X} (bound : e.nodes ≤ s) :
    (step x e).steps ≤ 6 * s :=
  (step_price x e).trans (Nat.mul_le_mul_left _ (e.depth_le.trans bound))

variable {P : Suite} {m q h s : Nat}

def byKeys (mark : User m → Bool) (e : Dispatch (User m) X) :
    Picker (ignoreTag (q := q) (h := h) (P := P)
      (fromInitial mark fun x ↦ value x e)) :=
  byInitial mark (fun x ↦ step x e) (fun x ↦ step_value x e)

theorem byKeys_within (mark : User m → Bool) (e : Dispatch (User m) X) (small : e.nodes ≤ s) :
    (byKeys (q := q) (h := h) (P := P) mark e).Within (firstPrice m (6*s)) :=
  byInitial_price _ _ _ fun x ↦ within x small

def byBoth (mark : BitsCode (Slot q) (m+1) s) (e : Dispatch (Slot q ⊕ User m) X) :
    Picker (h := h) (P := P)
      (fromHeader (BitsCode.read mark) fun t x ↦ value (Sum.elim t x) e) :=
  byHeader (BitsCode.execute mark) (fun t x ↦ step (Sum.elim t x) e)
    (BitsCode.execute_value mark) (fun _ _ ↦ step_value _ _)

theorem byBoth_within (mark : BitsCode (Slot q) (m+1) s) (e : Dispatch (Slot q ⊕ User m) X)
    (small : e.nodes ≤ s) : (byBoth (h := h) (P := P) (m := m) mark e).Within
      (headerPrice q m (Select.Meter.Log.fillBound (m+1) (BitsCode.unit s)) (6*s)) :=
  byHeader_price _ _ _ _ (BitsCode.execute_steps mark) (fun _ _ ↦ within _ small)

end Dispatch

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
