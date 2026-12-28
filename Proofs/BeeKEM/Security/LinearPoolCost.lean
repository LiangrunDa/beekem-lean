module

public import Proofs.BeeKEM.Security.LinearPoolFamily
public import Proofs.BeeKEM.Security.WavePoolTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Linear.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool
open Wave.Machine (receive setup)
open Cost (Tick)

abbrev Address := Nat × Nat × Nat

structure Target (Q h : Nat) where
  index : Fin Q
  branch : Bool
  layer : Fin h
  invert : Bool

def Target.request {Q h : Nat} (t : Target Q h) : Bool × Fin h := (true, t.layer)

def answer {Q h : Nat} (t : Target Q h) (b : Bool) : Bool := if t.invert then !b else b

def selectTarget (Q h : Nat) (a : Address) : Option (Target Q h) :=
  if hj : a.1 < Q then
    let j : Fin Q := ⟨a.1, hj⟩
    if a.2.1 < 1 ∧ a.2.2 < 2*h then
      match (Batch.Path.plan Prod.mk a.2.1).slot h h a.2.2 with
      | .idle => none
      | .run d flip => some ⟨j, d.1, d.2, flip⟩
    else none
  else none

variable {P : Suite} {W Ω : Type} {n h N Q p : Nat} {D : Cells P W n h N Q} {F : Roots P W n h N Q}

abbrev Code (D : Cells P W n h N Q) := ∀ j b, Cost.Pool.Viewers (D j b)
abbrev FinalCode (F : Roots P W n h N Q) := ∀ i, Cost.Pool.Viewers (F i)

def Limited (V : Code D) (p : Nat) : Prop :=
  ∀ j b, Cost.Pool.Limited (V j b) p

def FinalLimited (V : FinalCode F) (p : Nat) : Prop :=
  ∀ i, Cost.Pool.Limited (V i) p

def execute (f : Pool.Delivery P W n h N → Bool × Fin h → Bool)
    (D : Cells P W n h N Q) (a : Address) : Bool :=
  match selectTarget Q h a with
  | none => false
  | some t => answer t (f (D t.index t.branch) t.request)

theorem execute_eq (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → Ω → Bool)
    (b : Bool) (a : Address) (x : Ω) :
    execute (fun C d ↦ f C d b x) D a = run D f b (a.1, a.2, x) := by
  simp only [execute, selectTarget, run, Wave.select, Averaging.run, Averaging.play]
  split_ifs <;> try rfl
  cases (Batch.Path.plan Prod.mk a.2.1).slot h h a.2.2 <;> rfl

abbrev KeyCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P N → (Fin N → P.Coins) → (Fin N → P.DK) → Tick Bool

abbrev EncCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P N → Tick (Option (Wave.Machine.Query P N))

variable (V : Code D) (U : FinalCode F)

def hk : KeyCode P W n h N := fun a s y coins keys ↦
  match selectTarget Q h a with
  | none => ⟨false, 20⟩
  | some t =>
    let C := D t.index t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    let z := Cost.Path.hkrFinish (V t.index t.branch y.peer) t.request.1 t.request.2
      s.1 blocks y coins keys
    ⟨answer t z.value, z.steps + setup h N⟩

def se : EncCode P W n h N := fun a s y ↦
  match selectTarget Q h a with
  | none => ⟨none, 20⟩
  | some t =>
    let C := D t.index t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    let m := Cost.Path.messages (C.fixed y.peer) t.request.2 s.1 blocks y
    let finish ct :=
      let z := Cost.Path.cpaFinish (V t.index t.branch y.peer) t.request.1 t.request.2
        s.1 blocks y ct
      (⟨answer t z.value, z.steps⟩ : Tick Bool)
    ⟨some ⟨m.value.1, m.value.2, finish⟩, m.steps + setup h N⟩

def out := Wave.Machine.out (D := diagonal F) (fun i _ _ ↦ U i)

abbrev Raw (P : Suite) (W : Type) (n h N : Nat) :=
  Nat × (Nat × Nat) × Cost.Pool.Experiment P W n h N

def keyTrial (B : KeyCode P W n h N) (b : Bool) (x : Raw P W n h N) : Tick Bool :=
  let t := x.2.2
  B (x.1, x.2.1) t.1 (view t) t.2.2.2 (derived t b)

def encTrial (B : EncCode P W n h N) (b : Bool) (x : Raw P W n h N) : Tick Bool :=
  let t := x.2.2
  receive (B (x.1, x.2.1) t.1 (view t))
    (fun l r ↦ encrypt (P := P) t.2.2.1 (if b then l else r) t.2.2.2)

theorem hk_value (b : Bool) (x : Raw P W n h N) :
    (keyTrial (hk V) b x).value = runH D b x := by
  have law := execute_eq (D := D) Pool.Delivery.hkrAt b (x.1, x.2.1) x.2.2
  refine Eq.trans ?_ law
  simp only [keyTrial, hk, execute]
  cases selectTarget Q h (x.1, x.2.1) with
  | none => rfl
  | some t =>
    exact congrArg (answer t) (Cost.Pool.hk_value (V t.index t.branch) t.request b x.2.2)

theorem se_value (b : Bool) (x : Raw P W n h N) :
    (encTrial (se V) b x).value = runE D b x := by
  have law := execute_eq (D := D) Pool.Delivery.cpaAt b (x.1, x.2.1) x.2.2
  refine Eq.trans ?_ law
  simp only [encTrial, se, execute]
  cases selectTarget Q h (x.1, x.2.1) with
  | none => rfl
  | some t =>
    exact congrArg (answer t) (Cost.Pool.se_value (V t.index t.branch) t.request b x.2.2)

theorem out_value : Wave.Machine.publicTest (out U) = publicProgram F :=
  Wave.Machine.out_value (D := diagonal F) (fun i _ _ ↦ U i)

end Proofs.BeeKEM.Security.Linear.Machine
