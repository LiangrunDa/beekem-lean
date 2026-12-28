module

public import Proofs.BeeKEM.Security.PoolRequests
public import Proofs.BeeKEM.Security.CostPathOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Pool

open _root_.Proofs.BeeKEM.Security.Batch.Pool
open IdealSecret

variable {α W State : Type} {P : Suite} {n h N p w m : Nat}

def lookup : Nat → List α → Tick (Option α)
  | _, [] => ⟨none, 1⟩
  | 0, x :: _ => ⟨some x, 2⟩
  | i + 1, _ :: xs =>
    let t := lookup i xs
    ⟨t.value, t.steps + 2⟩

theorem lookup_value (i : Nat) (xs : List α) :
    (lookup i xs).value = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons x xs ih => cases i <;> simp [lookup, ih]

theorem lookup_steps (i : Nat) (xs : List α) :
    (lookup i xs).steps ≤ 2 * (i + 1) := by
  induction xs generalizing i with
  | nil => simp only [lookup]; omega
  | cons x xs ih =>
    cases i with
    | zero => exact le_refl _
    | succ i => exact (Nat.add_le_add_right (ih i) 2).trans (by omega)

def restrict (rows : List (Fin N)) (v : Version P) : Tick (Version P) :=
  let out := collect (fun j : Fin N ↦ lookup j.val v.boxes) rows
  ⟨{v with boxes := out.value}, out.steps + 2⟩

theorem restrict_value (rows : List (Fin N)) (v : Version P) :
    (restrict rows v).value = extract rows v := by
  simp only [restrict, collect_value, lookup_value, extract]

theorem restrict_steps {rows : List (Fin N)} (len : rows.length ≤ w) (v : Version P) :
    (restrict rows v).steps ≤ scanBound w (2 * N) + 2 :=
  Nat.add_le_add_right (collect_steps len fun j _ ↦
    (lookup_steps j.val v.boxes).trans (Nat.mul_le_mul_left 2 j.isLt)) 2

structure Code (C : Controller P W State n h N) where
  start : W → Header P n h N → Tick State
  request : Header P n h N → State → Tick (Option (Batch.Pool.Query h N))
  advance : Header P n h N → State → Fin h → Version P → Tick State
  finish : Header P n h N → State → Tick Bool
  starts : ∀ y a, (start y a).value = C.start y a
  requests : ∀ a s, (request a s).value = C.request a s
  advances : ∀ a s i v, (advance a s i v).value = C.advance a s i v
  finishes : ∀ a s, (finish a s).value = C.finish a s

variable {C : Controller P W State n h N} (F : Code C)

structure Bounded (F : Code C) (p w : Nat) : Prop where
  start : ∀ y a, (F.start y a).steps ≤ p
  request : ∀ a s, (F.request a s).steps ≤ p
  advance : ∀ a s i v, (F.advance a s i v).steps ≤ p
  finish : ∀ a s, (F.finish a s).steps ≤ p
  length : ∀ a s i rows, C.request a s = some (i, rows) → rows.length ≤ w

def play (a : Header P n h N) (vs : Fin h → Version P) : Nat → State → Tick Bool
  | 0, s => F.finish a s
  | k + 1, s =>
    let q := F.request a s
    match q.value with
    | none =>
      let out := F.finish a s
      ⟨out.value, q.steps + 1 + out.steps⟩
    | some (i, rows) =>
      let v := restrict rows (vs i)
      let t := F.advance a s i v.value
      let out := play a vs k t.value
      ⟨out.value, q.steps + v.steps + t.steps + 4 + out.steps⟩

theorem play_value (a : Header P n h N) (vs : Fin h → Version P) (m : Nat) (s : State) :
    (play F a vs m s).value = C.poll a (fun i rows ↦ extract rows (vs i)) m s := by
  induction m generalizing s with
  | zero => exact F.finishes _ _
  | succ m ih =>
    simp only [play, Controller.poll, F.requests]
    cases eq : C.request a s with
    | none => exact F.finishes _ _
    | some row =>
      obtain ⟨i, rows⟩ := row
      simp only [restrict_value, F.advances, ih]

def turn (N p w : Nat) := p + (scanBound w (2 * N) + 2) + p + 4

theorem play_steps (budget : Bounded F p w) (a : Header P n h N)
    (vs : Fin h → Version P) (m : Nat) (s : State) :
    (play F a vs m s).steps ≤ m * turn N p w + p := by
  induction m generalizing s with
  | zero => simpa only [play, Nat.zero_mul, Nat.zero_add] using budget.finish a s
  | succ m ih =>
    rw [play, Nat.succ_mul]
    simp only [F.requests]
    split
    · have lim : p + 1 ≤ turn N p w := by unfold turn; omega
      exact (Nat.add_le_add (Nat.add_le_add_right (budget.request a s) 1)
        (budget.finish a s)).trans (by omega)
    · rename_i i rows eq
      have one := restrict_steps (budget.length a s i rows eq) (vs i)
      exact (Nat.add_le_add (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (budget.request a s) one) (budget.advance _ _ _ _)) 4)
          (ih _)).trans (by unfold turn; omega)

def viewer (m : Nat) (pool : Fin N → P.PK) : Path.Viewer ((C.delivery m).fixed pool) where
  run y pk root vs v :=
    let focus := Path.table fun i ↦ (⟨(vs i).focus, 1⟩ : Tick P.PK)
    let a : Header P n h N := ⟨pool, pk, root, focus.value, v⟩
    let initial := F.start y a
    let out := play F a vs m initial.value
    ⟨out.value, focus.steps + initial.steps + out.steps + 5⟩
  correct := by
    intro y pk root vs v
    simp only [Path.table_value, F.starts, play_value]
    rfl

def viewBound (h N m p w : Nat) := (h * 4 + 2) + p + (m * turn N p w + p) + 5

theorem viewer_steps (budget : Bounded F p w) (m : Nat) (pool : Fin N → P.PK) :
    Path.Bounded (viewer F m pool) (viewBound h N m p w) := by
  intro y pk root vs v
  apply Nat.add_le_add_right _ 5
  exact Nat.add_le_add (Nat.add_le_add
    (Path.table_steps (p := 1) (fun _ ↦ le_refl _)) (budget.start _ _))
      (play_steps F budget _ _ _ _)

theorem view_poly {h N m p w : Nat → Nat} (hh : PolyBound h) (hn : PolyBound N)
    (hm : PolyBound m) (hp : PolyBound p) (hw : PolyBound w) :
    PolyBound (fun z ↦ viewBound (h z) (N z) (m z) (p z) (w z)) :=
  let ht := ((hp.add ((scan_poly hw ((PolyBound.const 2).mul hn)).add
    (PolyBound.const 2))).add hp).add (PolyBound.const 4)
  ((((hh.mul (PolyBound.const 4)).add (PolyBound.const 2)).add hp).add
    ((hm.mul ht).add hp)).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Cost.Pool
