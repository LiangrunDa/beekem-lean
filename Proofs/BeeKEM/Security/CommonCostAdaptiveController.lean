module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRead
public import Proofs.BeeKEM.Security.CommonAdaptiveDecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Cost (Tick)

structure Controller (P : Suite) (m q h : Nat) (I X σ : Type) where
  start : I → Tick σ
  step : σ → Tick (X ⊕ Field m q)
  next : σ → ∀ a : Field m q, a.Answer P h → Tick σ
  stop : σ → Tick X

namespace Controller

variable {P : Suite} {m q h d u : Nat} {I X σ : Type}
    (C : Controller P m q h I X σ) {w : Inputs P m q h} (R : Reader w)

structure Within (u : Nat) : Prop where
  start : ∀ input, (C.start input).steps ≤ u
  step : ∀ s, (C.step s).steps ≤ u
  next : ∀ s a b, (C.next s a b).steps ≤ u
  stop : ∀ s, (C.stop s).steps ≤ u

def expand : Nat → σ → Decision P m q h X
  | 0, s => .done (C.stop s).value
  | d+1, s =>
    match (C.step s).value with
    | .inl i => .done i
    | .inr a => .ask a fun b ↦ expand d (C.next s a b).value

def tree (d : Nat) (input : I) : Decision P m q h X :=
  C.expand d (C.start input).value

def drive : Nat → σ → Tick (X × List (Field m q))
  | 0, s =>
    let result := C.stop s
    ⟨(result.value,[]),result.steps+3⟩
  | d+1, s =>
    let cmd := C.step s
    match cmd.value with
    | .inl i => ⟨(i,[]),cmd.steps+4⟩
    | .inr a =>
      let y := R.get a
      let t := C.next s a y.value
      let tail := drive d t.value
      ⟨(tail.value.1,a :: tail.value.2),cmd.steps + y.steps + t.steps + tail.steps + 9⟩

def run (d : Nat) (input : I) : Tick (X × List (Field m q)) :=
  let state := C.start input
  let ans := C.drive R d state.value
  ⟨ans.value,state.steps + ans.steps + 2⟩

theorem drive_value (d : Nat) (s : σ) :
    (C.drive R d s).value = (C.expand d s).eval w := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    simp only [drive, expand]
    cases (C.step s).value with
    | inl => rfl
    | inr => simp only [Decision.eval, R.correct, ih]

theorem run_value (d : Nat) (input : I) :
    (C.run R d input).value = (C.tree d input).eval w :=
  C.drive_value R d _

theorem length (d : Nat) (s : σ) :
    (C.drive R d s).value.2.length ≤ d := by
  induction d generalizing s with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [drive]
    cases (C.step s).value with
    | inl => exact Nat.zero_le _
    | inr => exact Nat.succ_le_succ (ih _)

theorem run_length (d : Nat) (input : I) :
    (C.run R d input).value.2.length ≤ d :=
  C.length R d _

def cycleCost (h u : Nat) := u + readCost h + u + 9

def driveCost (h d u : Nat) := d * cycleCost h u + u + 4

def runCost (h d u : Nat) := u + driveCost h d u + 2

theorem drive_steps (s : σ) (cheap : R.Within) (single : C.Within u) :
    (C.drive R d s).steps ≤ driveCost h d u := by
  induction d generalizing s with
  | zero =>
    exact (Nat.add_le_add (single.stop s) (by decide : 3 ≤ 4)).trans
      (by simp [driveCost])
  | succ d ih =>
    have first := single.step s
    simp only [drive, driveCost, Nat.succ_mul]
    cases (C.step s).value with
    | inl => exact Nat.add_le_add_right (first.trans (Nat.le_add_left _ _)) 4
    | inr a =>
      have pay := Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add first (cheap a)) (single.next s a (R.get a).value))
        (ih (C.next s a (R.get a).value).value)) 9
      apply pay.trans
      simp only [driveCost,cycleCost]
      omega

theorem run_steps (input : I) (cheap : R.Within) (single : C.Within u) :
    (C.run R d input).steps ≤ runCost h d u :=
  Nat.add_le_add_right (Nat.add_le_add (single.start input) (C.drive_steps R _ cheap single)) 2

theorem run_poly {h d u : Nat → Nat}
    (ph : PolyBound h) (pd : PolyBound d) (pu : PolyBound u) :
    PolyBound (fun z ↦ runCost (h z) (d z) (u z)) :=
  let each := ((pu.add (read_poly ph)).add pu).add (PolyBound.const 9)
  (pu.add (((pd.mul each).add pu).add (PolyBound.const 4))).add (PolyBound.const 2)

end Controller

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
