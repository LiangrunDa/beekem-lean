module

public import Proofs.BeeKEMVariants.D1.Index.TreeEdit
public import Proofs.BeeKEMVariants.D1.Index.TreeScan
public import Proofs.BeeKEMVariants.D1.Index.TreeBuild
public import Proofs.BeeKEMVariants.D1.Tables.RosterEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open HotRoster
open Proofs.BeeKEM.Variants.C1.Threshold

variable {M : Nat} {t : Tree (Key M)} {e : Edit M}

def single (e : Edit M) (t : Tree (Key M)) : Tree (Key M) × Nat :=
  match e with
  | .keep => (t, 1)
  | .drop k => dropKey k t
  | .add k => add k t

theorem single_spec (h : Valid t) (ok : Edit.Valid (keys t) e) :
    Valid (single e t).1 ∧ keys (single e t).1 = e.apply (keys t) ∧
      (single e t).2 ≤ levels t.size := by
  cases e with
  | keep =>
    refine ⟨h, rfl, ?_⟩
    change 1 ≤ levels t.size
    exact Nat.le_trans (Nat.succ_pos _) (height_log h.bal)
  | drop k =>
    have d := drop_valid h k
    exact ⟨d.1, d.2.2, d.2.1⟩
  | add k =>
    have a := add_valid h k
    refine ⟨a.1, ?_, a.2.1⟩
    have ord := Edit.sorted (e := .add k) h.order ok
    change keys (add k t).1 = _
    rw [(add_spec k t).1]
    exact ordered_insert h k ord

def addList (k : Key M) : List (Key M) → List (Key M) × Nat
  | [] => ([k], 1)
  | z :: xs =>
    if k ≤ z then (k :: z :: xs, 1)
    else
      let out := addList k xs
      (z :: out.1, out.2 + 1)

def dropList (k : Key M) : List (Key M) → List (Key M) × Nat
  | [] => ([], 1)
  | z :: xs =>
    if z == k then (xs, 1)
    else
      let out := dropList k xs
      (z :: out.1, out.2 + 1)

def streamEdit (e : Edit M) (xs : List (Key M)) : List (Key M) × Nat :=
  match e with
  | .keep => (xs, 1)
  | .drop k => dropList k xs
  | .add k => addList k xs

theorem stream_spec (e : Edit M) (xs : List (Key M)) :
    (streamEdit e xs).1 = e.apply xs ∧ (streamEdit e xs).2 ≤ xs.length + 1 := by
  cases e with
  | keep => exact ⟨rfl, Nat.succ_pos _⟩
  | drop k =>
    induction xs with
    | nil => exact ⟨rfl, Nat.le_refl _⟩
    | cons z xs ih =>
      simp only [streamEdit, dropList, Edit.apply, List.erase_cons, List.length_cons] at ih ⊢
      split
      · exact ⟨rfl, Nat.succ_pos _⟩
      · exact ⟨congrArg (z :: ·) ih.1, Nat.succ_le_succ ih.2⟩
  | add k =>
    induction xs with
    | nil =>
      simp only [streamEdit, addList, Edit.apply, List.orderedInsert_nil]
      exact ⟨True.intro, Nat.le_refl _⟩
    | cons z xs ih =>
      simp only [streamEdit, addList, Edit.apply, List.orderedInsert_cons, List.length_cons] at ih ⊢
      split
      · exact ⟨rfl, Nat.succ_pos _⟩
      · exact ⟨congrArg (z :: ·) ih.1, Nat.succ_le_succ ih.2⟩

def eligible (p : Nat) (k : Key M) := decide (stamp k ≤ p)

theorem scan_eq (p : Nat) (xs : List (Key M)) :
    xs.takeWhile (eligible p) = (scan stamp p xs).1 := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    rw [List.takeWhile_cons, scan]
    by_cases pass : stamp k ≤ p <;> simp [eligible, pass, ← ih]

structure Generation (K : Type) where
  tag : Nat
  root : Tree K

structure Handle (K : Type) where
  tag : Nat
  payload : Option K

def resolve {K : Type} (g : Generation K) (old : Handle K) : Option K :=
  if old.tag = g.tag then old.payload else none

def switch {K : Type} (g : Generation K) (fresh : Tree K) : Generation K × Generation K :=
  (⟨g.tag + 1, fresh⟩, g)

theorem switch_spec {K : Type} (g : Generation K) (fresh : Tree K) :
    (switch g fresh).2 = g ∧ (switch g fresh).1.root = fresh ∧
    ∀ old : Handle K, old.tag ≤ g.tag → resolve (switch g fresh).1 old = none := by
  refine ⟨rfl, rfl, ?_⟩
  intro old le
  exact ite_eq_right (show old.tag ≠ g.tag + 1 by omega)

structure Output (M : Nat) where
  live : Generation (Key M)
  returned : Option (Generation (Key M))
  emitted : Option (List (Key M))
  frames : Nat

def revise (g : Generation (Key M)) (e : Edit M) : Output M :=
  let out := single e g.root
  ⟨⟨g.tag, out.1⟩, none, none, out.2 + 1⟩

def refresh (g : Generation (Key M)) (p : Nat) (e : Edit M) : Output M :=
  let a := collect (eligible p) g.root
  let b := streamEdit e a.1
  let z := build b.1
  let pair := switch g z.1
  ⟨pair.1, some pair.2, some b.1, a.2 + b.2 + z.2 + 1⟩

def exceptional (real : Bool) (n p : Nat) : Bool := real && decide (p < n)

def changeRoster (g : Generation (Key M)) (real : Bool) (n p : Nat) (e : Edit M) : Output M :=
  if exceptional real n p then refresh g p e else revise g e

variable {g : Generation (Key M)} {p : Nat}

theorem revise_spec (h : Valid g.root) (ok : Edit.Valid (keys g.root) e) :
    let out := revise g e
    Valid out.live.root ∧ keys out.live.root = e.apply (keys g.root) ∧
      out.live.tag = g.tag ∧ out.returned = none ∧ out.emitted = none ∧
      out.frames ≤ levels g.root.size + 1 := by
  obtain ⟨valid, eq, cost⟩ := single_spec h ok
  exact ⟨valid, eq, rfl, rfl, rfl, Nat.succ_le_succ cost⟩

theorem refresh_spec (h : Valid g.root)
    (ok : Edit.Valid ((keys g.root).takeWhile (eligible p)) e) :
    let xs := e.apply ((keys g.root).takeWhile (eligible p))
    let out := refresh g p e
    Valid out.live.root ∧ keys out.live.root = xs ∧ out.live.tag = g.tag + 1 ∧
      out.returned = some g ∧ out.emitted = some xs ∧
      out.frames ≤ levels g.root.size + 7 * xs.length + 9 := by
  let a := collect (eligible p) g.root
  let b := streamEdit e a.1
  have specA : a.1 = (keys g.root).takeWhile (eligible p) := collect_eq _ _
  have specB : b.1 = e.apply a.1 := (stream_spec e a.1).1
  have ord : b.1.Pairwise (· < ·) := by
    rw [specB, specA]
    exact Edit.sorted (h.order.sublist (List.takeWhile_sublist _)) ok
  obtain ⟨_, rebuilt, _, costZ⟩ := build_spec b.1
  have costA : a.2 ≤ 3 * a.1.length + levels g.root.size + 1 := collect_cost _ h.bal
  have costB : b.2 ≤ a.1.length + 1 := (stream_spec e a.1).2
  have len : a.1.length ≤ b.1.length + 1 := by
    rw [specB]
    exact (e.length _).1
  have eq : b.1 = e.apply ((keys g.root).takeWhile (eligible p)) := by rw [specB, specA]
  refine ⟨build_valid ord, rebuilt.trans eq, rfl, rfl, congrArg some eq, ?_⟩
  change a.2 + b.2 + (build b.1).2 + 1 ≤ _
  rw [← eq]
  omega

end BeeKEMVariants.Dynamic.RosterTree
