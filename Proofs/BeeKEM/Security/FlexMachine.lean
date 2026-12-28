module

public import Proofs.BeeKEM.Security.FlexCost
public import Proofs.BeeKEM.Security.WavePoolCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open Cost (Tick)
open Wave.Machine (receive)

abbrev Address := Nat × Nat

structure Target (Q h : Nat) where
  index : Fin Q
  branch : Bool
  layer : Fin h

def target (Q h : Nat) (a : Address) : Option (Target Q h) :=
  if hj : a.1 < Q then
    if hl : a.2 < 2*h then
      if lt : a.2 < h then some ⟨⟨a.1, hj⟩, true, ⟨a.2, lt⟩⟩
      else some ⟨⟨a.1, hj⟩, false, ⟨a.2-h, by omega⟩⟩
    else none
  else none

def answer (branch b : Bool) := if branch then b else !b

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}

abbrev Code (D : Cells P W n h N Q) := ∀ j b, Viewer (D j b)

def Limited (V : Code D) (p : Nat) := ∀ j b, Within (V j b) p

def execute (D : Cells P W n h N Q) (a : Address)
    (f : Delivery P W n h N → Fin h → Bool) : Bool :=
  match target Q h a with
  | none => false
  | some t => answer t.branch (f (D t.index t.branch) t.layer)

theorem execute_eq (a : Address) (f : Delivery P W n h N → Fin h → Bool) :
    execute D a f =
      Averaging.play Q h (fun _ ↦ h) (compile D Prod.mk).table
        (fun x ↦ f x.1 x.2) a.1 a.2 := by
  by_cases hj : a.1 < Q
  · by_cases hl : a.2 < 2*h
    · by_cases lt : a.2 < h
      · simp [execute, target, hj, hl, lt, Averaging.play, compile, row, Averaging.Row.slot,
          Averaging.Slot.play, answer]
      · have back : a.2 - h < h := by omega
        simp [execute, target, hj, hl, lt, back, Averaging.play, compile, row, Averaging.Row.slot,
          Averaging.Slot.play, answer]
    · simp [execute, target, hj, hl, Averaging.play]
  · simp [execute, target, hj, Averaging.play]

abbrev KeyCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P (N+1) →
    (Fin (N+1) → P.Coins) → (Fin (N+1) → P.DK) → Tick Bool

abbrev EncCode (P : Suite) (W : Type) (n h N : Nat) :=
  Address → Private P W n h N → Public P N → Tick (Option (Wave.Machine.Query P N))

def draws (h N : Nat) := 6 + h * (2 + 2 * N)

def setup (h N : Nat) := 3 * draws h N + 32

variable (V : Code D)

def hk : KeyCode P W n h N := fun a s y coins keys ↦
  match target Q h a with
  | none => ⟨false, 12⟩
  | some t =>
    let z := hkrFinish (V t.index t.branch) t.layer s y coins keys
    ⟨answer t.branch z.value, z.steps + setup h N⟩

def se : EncCode P W n h N := fun a s y ↦
  match target Q h a with
  | none => ⟨none, 12⟩
  | some t =>
    let pair := messages (D t.index t.branch) t.layer s y
    let finish ct :=
      let z := cpaFinish (V t.index t.branch) t.layer s y ct
      (⟨answer t.branch z.value, z.steps⟩ : Tick Bool)
    ⟨some ⟨pair.value.1, pair.value.2, finish⟩, pair.steps + setup h N⟩

def keyTrial (B : KeyCode P W n h N) (b : Bool) (x : Address × Extended P W n h N) : Tick Bool :=
  B x.1 x.2.1 (view x.2) x.2.2.2.2 (Batch.derived x.2 b)

def encTrial (B : EncCode P W n h N) (b : Bool) (x : Address × Tape P W n h N) : Tick Bool :=
  receive (B x.1 x.2.1 (view x.2))
    (fun l r ↦ encrypt (P := P) x.2.2.2.1 (if b then l else r) x.2.2.2.2)

theorem hk_value (b : Bool) (x : Address × Extended P W n h N) :
    (keyTrial (hk V) b x).value = execute D x.1 (fun C i ↦ (C.nike i).run b x.2) := by
  simp only [keyTrial, hk, execute]
  cases target Q h x.1 with
  | none => rfl
  | some t => exact congrArg (answer t.branch) (hkr_value _ _ _ _ _ _)

theorem se_value (b : Bool) (x : Address × Tape P W n h N) :
    (encTrial (se V) b x).value = execute D x.1 (fun C i ↦ (C.se i).run b x.2) := by
  simp only [encTrial, se, execute]
  cases target Q h x.1 with
  | none => rfl
  | some t =>
    simp only [receive]
    cases b <;> exact congrArg (answer t.branch) (cpa_value _ _ _ _ _)

theorem legal (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) :
    ∀ a s y r, (se V a s y).value = some r → len r.left = len r.right :=
  fun _ _ _ _ _ ↦ fixed _ _

end Proofs.BeeKEM.Security.Flex.Machine
