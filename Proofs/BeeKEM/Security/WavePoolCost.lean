module

public import Proofs.BeeKEM.Security.WavePoolFamily
public import Proofs.BeeKEM.Security.CostPoolProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool
open Cost (Tick)

abbrev Address := Nat × Nat × Nat × Nat

structure Target (Q h : Nat) where
  first : Fin Q
  second : Fin Q
  branch : Bool
  request : Bool × Fin h
  invert : Bool

def selectTarget (Q h : Nat) (a : Address) : Option (Target Q h) :=
  if hi : a.1 < Q then
    if hj : a.2.1 < Q then
      let i : Fin Q := ⟨a.1, hi⟩
      let j : Fin Q := ⟨a.2.1, hj⟩
      if i < j then none
      else if a.2.2.1 < 1 ∧ a.2.2.2 < 2*h then
        match (Batch.Path.plan Prod.mk a.2.2.1).slot h h a.2.2.2 with
        | .idle => none
        | .run d flip =>
          if j = i then some ⟨i, i, true, d, flip⟩
          else some ⟨i, j, d.1, (true, d.2), flip⟩
      else none
    else none
  else none

variable {P : Suite} {W Ω : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}

abbrev Code (D : Cells P W n h N Q) := ∀ i j d, Cost.Pool.Viewers (D i j d)

def Limited (V : Code D) (p : Nat) : Prop :=
  ∀ i j d, Cost.Pool.Limited (V i j d) p

def answer (t : Target Q h) (b : Bool) : Bool := if t.invert then !b else b

def execute (f : Pool.Delivery P W n h N → Bool × Fin h → Bool)
    (D : Cells P W n h N Q) (a : Address) : Bool :=
  match selectTarget Q h a with
  | none => false
  | some t => answer t (f (D t.first t.second t.branch) t.request)

theorem execute_eq (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool)
    (b : Bool) (a : Address) (x : Ω) :
    execute (fun C d ↦ f C d b x) D a =
      sample (call D f) b (a.1, a.2.1, a.2.2, x) := by
  simp only [execute, selectTarget, sample, Wave.select, call, Averaging.run, Averaging.play]
  split_ifs <;> try rfl
  all_goals cases (Batch.Path.plan Prod.mk a.2.2.1).slot h h a.2.2.2 <;>
    simp_all [Averaging.Slot.play, answer, route]

def setup (h N : Nat) := N * 5 + 5 + 3 * Cost.Pool.draws h N + 32

def limit (h N p : Nat) := Cost.Pool.bound h N p + 20

abbrev KeyCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P N → (Fin N → P.Coins) → (Fin N → P.DK) → Tick Bool

structure Query (P : Suite) (N : Nat) where
  left : P.SK
  right : P.SK
  finish : (Fin N → P.CT) → Tick Bool

abbrev EncCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P N → Tick (Option (Query P N))

abbrev OutCode (P : Suite) (W : Type) (n h N : Nat) :=
  Root.Output P n → Side P W h N → Tick Bool

def receive (a : Tick (Option (Query P N))) (send : P.SK → P.SK → Fin N → P.CT) : Tick Bool :=
  match a.value with
  | none => ⟨false, a.steps⟩
  | some q =>
    let z := q.finish (send q.left q.right)
    ⟨z.value, a.steps + 1 + z.steps⟩

variable (V : Code D)

def hk : KeyCode P W n h N := fun a s y coins keys ↦
  match selectTarget Q h a with
  | none => ⟨false, 20⟩
  | some t =>
    let C := D t.first t.second t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    let z := Cost.Path.hkrFinish (V t.first t.second t.branch y.peer) t.request.1 t.request.2
      s.1 blocks y coins keys
    ⟨answer t z.value, z.steps + setup h N⟩

def se : EncCode P W n h N := fun a s y ↦
  match selectTarget Q h a with
  | none => ⟨none, 20⟩
  | some t =>
    let C := D t.first t.second t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    let m := Cost.Path.messages (C.fixed y.peer) t.request.2 s.1 blocks y
    let finish ct :=
      let z := Cost.Path.cpaFinish (V t.first t.second t.branch y.peer) t.request.1 t.request.2
        s.1 blocks y ct
      (⟨answer t z.value, z.steps⟩ : Tick Bool)
    ⟨some ⟨m.value.1, m.value.2, finish⟩, m.steps + setup h N⟩

def out : OutCode P W n h N := fun y x ↦
  if hi : x.1 < Q then
    let i : Fin Q := ⟨x.1, hi⟩
    let z := Cost.Pool.output (V i i true) (y, x.2)
    ⟨z.value, z.steps + 6⟩
  else ⟨false, 6⟩

end Proofs.BeeKEM.Security.Wave.Machine
