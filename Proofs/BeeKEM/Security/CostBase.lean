module

public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

structure Tick (α : Type) where
  value : α
  steps : Nat

namespace Tick

variable {α β : Type}

def map (f : α → β) (x : Tick α) : Tick β := ⟨f x.value, x.steps + 1⟩

def both (x y : Tick Bool) : Tick Bool :=
  ⟨x.value && y.value, x.steps + y.steps + 1⟩

def either (x y : Tick Bool) : Tick Bool :=
  ⟨x.value || y.value, x.steps + y.steps + 1⟩

def implies (x y : Tick Bool) : Tick Bool :=
  ⟨!x.value || y.value, x.steps + y.steps + 2⟩

@[simp] theorem both_true (x y : Tick Bool) :
    (x.both y).value = true ↔ x.value = true ∧ y.value = true := by simp [both]

@[simp] theorem either_true (x y : Tick Bool) :
    (x.either y).value = true ↔ x.value = true ∨ y.value = true := by simp [either]

@[simp] theorem implies_true (x y : Tick Bool) :
    (x.implies y).value = true ↔ (x.value = true → y.value = true) := by
  cases hx : x.value <;> simp [implies, hx]

end Tick

variable {α β : Type} {xs : List α} {q p n m : Nat}

def scanBound (q p : Nat) := q * (p + 1) + 1

theorem scan_mono (hq : q ≤ n) (hp : p ≤ m) : scanBound q p ≤ scanBound n m :=
  Nat.add_le_add_right (Nat.mul_le_mul hq (Nat.add_le_add_right hp 1)) 1

theorem scan_poly {q p : Nat → Nat} (hq : PolyBound q) (hp : PolyBound p) :
    PolyBound (fun z ↦ scanBound (q z) (p z)) :=
  (hq.mul (hp.add (PolyBound.const 1))).add (PolyBound.const 1)

theorem poly_of_le {q p : Nat → Nat} (hp : PolyBound p) (le : ∀ z, q z ≤ p z) :
    PolyBound q := by
  obtain ⟨d, k, h⟩ := hp
  exact ⟨d, k, fun z hz ↦ (le z).trans (h z hz)⟩

def scan (combine : Bool → Bool → Bool) (base : Bool) (f : α → Tick Bool) : List α → Tick Bool
  | [] => ⟨base, 1⟩
  | x :: rest =>
    let head := f x
    let tail := scan combine base f rest
    ⟨combine head.value tail.value, head.steps + tail.steps + 1⟩

def every (xs : List α) (f : α → Tick Bool) : Tick Bool := scan and true f xs

def someOf (xs : List α) (f : α → Tick Bool) : Tick Bool := scan or false f xs

@[simp] theorem every_true (xs : List α) (f : α → Tick Bool) :
    (every xs f).value = true ↔ ∀ x ∈ xs, (f x).value = true := by
  unfold every
  induction xs <;> simp_all [scan]

@[simp] theorem someOf_true (xs : List α) (f : α → Tick Bool) :
    (someOf xs f).value = true ↔ ∃ x ∈ xs, (f x).value = true := by
  unfold someOf
  induction xs <;> simp_all [scan]

theorem scan_steps (combine : Bool → Bool → Bool) (base : Bool) {f : α → Tick Bool}
    (len : xs.length ≤ q) (each : ∀ x ∈ xs, (f x).steps ≤ p) :
    (scan combine base f xs).steps ≤ scanBound q p := by
  apply le_trans _ (scan_mono len (le_refl p))
  clear len
  induction xs with
  | nil => simp [scan, scanBound]
  | cons x xs ih =>
    have hx := each x (by simp)
    have ht := ih (fun a ha ↦ each a (List.mem_cons_of_mem _ ha))
    simp only [scanBound, scan, List.length_cons, Nat.succ_mul] at ht ⊢
    omega

theorem every_steps {f : α → Tick Bool}
    (len : xs.length ≤ q) (each : ∀ x ∈ xs, (f x).steps ≤ p) :
    (every xs f).steps ≤ scanBound q p :=
  scan_steps _ _ len each

theorem someOf_steps {f : α → Tick Bool}
    (len : xs.length ≤ q) (each : ∀ x ∈ xs, (f x).steps ≤ p) :
    (someOf xs f).steps ≤ scanBound q p :=
  scan_steps _ _ len each

def collect (f : α → Tick (Option β)) : List α → Tick (List β)
  | [] => ⟨[], 1⟩
  | x :: rest =>
    let head := f x
    let tail := collect f rest
    let out := match head.value with
      | none => tail.value
      | some b => b :: tail.value
    ⟨out, head.steps + tail.steps + 1⟩

theorem collect_value (f : α → Tick (Option β)) (xs : List α) :
    (collect f xs).value = xs.filterMap (fun x ↦ (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect, List.filterMap_cons, ih]
    cases (f x).value <;> rfl

@[simp] theorem collect_mem {f : α → Tick (Option β)} {b : β} :
    b ∈ (collect f xs).value ↔ ∃ x ∈ xs, (f x).value = some b := by
  rw [collect_value, List.mem_filterMap]

theorem collect_length (f : α → Tick (Option β)) (xs : List α) :
    (collect f xs).value.length ≤ xs.length := by
  rw [collect_value]
  exact List.length_filterMap_le _ _

theorem collect_steps {f : α → Tick (Option β)} (len : xs.length ≤ q)
    (each : ∀ x ∈ xs, (f x).steps ≤ p) :
    (collect f xs).steps ≤ scanBound q p := by
  apply le_trans _ (scan_mono len (le_refl p))
  clear len
  induction xs with
  | nil => simp [collect, scanBound]
  | cons x xs ih =>
    have hx := each x (by simp)
    have ht := ih (fun a ha ↦ each a (List.mem_cons_of_mem _ ha))
    simp only [scanBound, collect, List.length_cons, Nat.succ_mul] at ht ⊢
    omega

end Proofs.BeeKEM.Security.Cost
