module

public import Proofs.BeeKEMVariants.D1.Leaves

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap

variable {α : Type} {n i j v : ℕ} {t u : Layout α}

def branch (x : Node α) (j : ℕ) : Node α :=
  match x with
  | .leaf _ => x
  | .fork _ l r => if j % 2 = 0 then l else r

theorem branch_eq (wired : Wired n t) (h : i ∈ parents n)
    (child : j = 2*i ∨ j = 2*i+1) :
    branch (t i) j = t j := by
  obtain ⟨a,e⟩ := wired i h
  rcases child with rfl | rfl
  · rw [e,branch,ite_eq_left (by omega)]
  · rw [e,branch,ite_eq_right (by omega)]

structure Cursor (α : Type) where
  pos : ℕ
  here : Node α
  stack : List (Node α)
  down : ℕ

def seek (root : Node α) (v : ℕ) : Cursor α :=
  if _ : 2 ≤ v then
    let p := seek root (v / 2)
    ⟨v, branch p.here v, p.here :: p.stack, p.down + 1⟩
  else ⟨v, root, [], 0⟩
termination_by v
decreasing_by omega

def ancestors (t : Layout α) (v : ℕ) : List (Node α) :=
  if _ : 2 ≤ v then t (v / 2) :: ancestors t (v / 2) else []
termination_by v
decreasing_by omega

theorem seek_spec (wired : Wired n t) (pos : 0 < v) (bound : v < 2*n) :
    seek (t 1) v = ⟨v,t v,ancestors t v,Nat.log 2 v⟩ := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [seek,ancestors]
    split
    · rename_i h
      rw [ih (v/2) (by omega) (by omega) (by omega),
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) h]
      have hp : v / 2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      exact congrArg
        (fun w ↦ Cursor.mk v w (t (v/2) :: ancestors t (v/2)) (Nat.log 2 (v/2)+1))
        (branch_eq wired hp (by omega))
    have e : v = 1 := by omega
    rw [Nat.log_of_lt (by omega : v < 2), e]

theorem seek_cost (wired : Wired n t) (pos : 0 < v) (bound : v < 2*n) :
    (seek (t 1) v).down ≤ Nat.clog 2 n := by
  rw [seek_spec wired pos bound]
  simpa only [Heap.length] using depth bound

def Cursor.replace (a : Cursor α) (x : Node α) := {a with here := x}

def Cursor.ascend (a : Cursor α) (i : ℕ) (x : Node α) : Cursor α :=
  if a.pos / 2 = i then ⟨i,x,a.stack.tail,a.down⟩ else a

def top (a b : Cursor α) := max (a.pos / 2) (b.pos / 2)

def saved (a b : Cursor α) (i : ℕ) : Node α :=
  if a.pos / 2 = i then a.stack.headD a.here else b.stack.headD b.here

def resolve (a b : Cursor α) (old : Node α) (j : ℕ) : Node α :=
  if a.pos = j then a.here else if b.pos = j then b.here else branch old j

def parent (nm : ℕ → α) (a b : Cursor α) (i : ℕ) : Node α :=
  let old := saved a b i
  .fork (nm i) (resolve a b old (2*i)) (resolve a b old (2*i+1))

structure Output (α : Type) where
  root : Node α
  writes : List (ℕ × Node α)
  rounds : ℕ

def Output.prepend (o : Output α) (i : ℕ) (x : Node α) :=
  {o with writes := (i,x)::o.writes, rounds := o.rounds+1}

theorem decreases (a b : Cursor α) (x : Node α) (h : top a b ≠ 0) :
    (a.ascend (top a b) x).pos + (b.ascend (top a b) x).pos < a.pos + b.pos := by
  unfold Cursor.ascend top at *
  split_ifs <;> (try dsimp) <;> omega

def merge (nm : ℕ → α) (a b : Cursor α) : Output α :=
  if _ : top a b = 0 then ⟨a.here,[],0⟩ else
    let i := top a b
    let x := parent nm a b i
    let rest := merge nm (a.ascend i x) (b.ascend i x)
    rest.prepend i x
termination_by a.pos+b.pos
decreasing_by exact decreases a b _ (by assumption)

def Output.ids (o : Output α) := o.writes.map Prod.fst

structure Correct (o : Output α) (u : Layout α) (nm : ℕ → α) (dirty : Finset ℕ) : Prop where
  root : o.root = u 1
  order : o.ids.Pairwise (· > ·)
  keys : ∀ i, i ∈ o.ids ↔ i ∈ dirty
  stored : ∀ i y, (i,y) ∈ o.writes →
    y = u i ∧ y = .fork (nm i) (u (2*i)) (u (2*i+1))
  count : o.rounds = dirty.card
  size : o.writes.length = o.rounds

variable {nm : ℕ → α} {D : Finset ℕ} {o : Output α}

theorem empty (u : Layout α) (nm : ℕ → α) :
    Correct ⟨u 1,[],0⟩ u nm ∅ := by
  constructor <;> simp [Output.ids]

theorem Correct.push (ok : Correct o u nm D) (hi : ∀ j ∈ D, j < i)
    (join : u i = .fork (nm i) (u (2*i)) (u (2*i+1))) :
    Correct (o.prepend i (u i)) u nm (insert i D) := by
  have miss : i ∉ D := fun m ↦ (hi i m).false
  constructor
  · exact ok.root
  · exact List.pairwise_cons.mpr ⟨fun j h ↦ hi j ((ok.keys j).mp h), ok.order⟩
  · intro j
    change j ∈ i :: o.ids ↔ _
    rw [List.mem_cons,Finset.mem_insert,ok.keys]
  · intro j y h
    rcases List.mem_cons.mp h with eq | rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨rfl,join⟩
    exact ok.stored _ _ rest
  · rw [Output.prepend, Finset.card_insert_of_notMem miss, ok.count]
  · simp only [Output.prepend,List.length_cons,ok.size]

end BeeKEMVariants.Dynamic.D1Path
