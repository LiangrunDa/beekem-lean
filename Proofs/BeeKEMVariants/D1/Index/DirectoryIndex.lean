module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryGraft

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Tree

structure Index where
  root : Option Tree
  used : Nat

namespace Index

def empty : Index := ⟨none,0⟩

def leaves (s : Index) := s.root.elim 0 Tree.leaves
def branches (s : Index) := s.root.elim 0 Tree.branches
def bits (s : Index) := s.root.elim 0 Tree.bits

def read (s : Index) (q : Bits) : Option Nat × Nat :=
  match s.root with
  | none => (none,1)
  | some t => t.find q

def lookup (s : Index) (q : Bits) := (s.read q).1

structure Valid (s : Index) : Prop where
  shape : ∀ t, s.root = some t → Good 0 t
  count : s.leaves = s.used
  bound : ∀ {q id}, s.lookup q = some id → id < s.used
  unique : ∀ {q k id}, s.lookup q = some id → s.lookup k = some id → q = k
  all : ∀ id < s.used, ∃ q, s.lookup q = some id

theorem valid_empty : Valid empty := by
  constructor <;> simp [empty,lookup,read,leaves]

variable {s : Index} {t : Tree} {q k : Bits} {id n : Nat}

theorem Valid.space (h : Valid s) : s.branches = s.used - 1 := by
  rw [← h.count, branches, leaves]
  cases s.root with
  | none => rfl
  | some t =>
    simp only [Option.elim_some]
    rw [← t.branches_eq]
    rfl

theorem Valid.read_cost (h : Valid s) (q : Bits) : (s.read q).2 ≤ 2 * span q + 3 := by
  cases eq : s.root with
  | none =>
    simp only [read,eq]
    omega
  | some t =>
    simp only [read,eq]
    exact find_cost (h.shape _ eq) q

structure Reply where
  state : Index
  slot : Nat
  fresh : Bool
  frames : Nat

def intern (s : Index) (q : Bits) : Reply :=
  match s.root with
  | none => ⟨⟨some (.tip ⟨q,s.used⟩),s.used+1⟩,s.used,true,2⟩
  | some t =>
    let e := candidate q t
    let cmp := compareBits q e.1.key
    if cmp.1 = span q then ⟨s,e.1.id,false,e.2+cmp.2+1⟩
    else
      let next := place ⟨q,s.used⟩ cmp.1 t
      ⟨⟨some next.1,s.used+1⟩,s.used,true,e.2+cmp.2+next.2+2⟩

inductive Added (s : Index) (q : Bits) : Tree → Prop
  | first (empty : s.root = none) : Added s q (.tip ⟨q,s.used⟩)
  | split {t t' d n} (root : s.root = some t) (diff : Diff q (candidate q t).1.key d)
      (path : Graft ⟨q,s.used⟩ d t t' n) : Added s q t'

inductive Effect (s : Index) (q : Bits) : Reply → Prop
  | hit {id frames} (found : s.lookup q = some id) (cost : frames ≤ 3 * span q + 5) :
      Effect s q ⟨s,id,false,frames⟩
  | miss {t frames} (absent : s.lookup q = none) (add : Added s q t)
      (good : Good 0 t) (cost : frames ≤ 3 * span q + 5) :
      Effect s q ⟨⟨some t,s.used+1⟩,s.used,true,frames⟩

theorem effect (h : Valid s) (q : Bits) : Effect s q (s.intern q) := by
  cases eq : s.root with
  | none =>
    simp only [intern,eq]
    exact .miss (by simp only [lookup,read,eq]) (.first eq) (.tip (Nat.zero_le _)) (by omega)
  | some t =>
    have good := h.shape t eq
    have one := candidate_cost (q := q) good (Nat.zero_le _)
    simp only [intern,eq]
    obtain ⟨two, ⟨done,_⟩ | ⟨lt,diff⟩⟩ := compareBits_spec q (candidate q t).1.key
    · rw [ite_eq_left done]
      exact .hit (by simp only [lookup,read,eq,Tree.find,done,ite_true]) (by omega)
    · rw [ite_eq_right lt.ne]
      have three := place_cost good ⟨q,s.used⟩ (Nat.zero_le (compareBits q (candidate q t).1.key).1)
      exact .miss (by simp only [lookup,read,eq,Tree.find,ite_eq_right lt.ne])
        (.split eq diff (place_graft ..)) (place_valid good (Nat.zero_le _) diff) (by omega)

theorem Added.space (add : Added s q t) :
    t.leaves = s.leaves + 1 ∧ t.bits = s.bits + q.size := by
  cases add with
  | first empty =>
    simp only [leaves,bits,empty,Option.elim_none,Tree.bits,Tree.leaves,Nat.zero_add,and_self]
  | split root _ path =>
    rw [leaves,bits,root]
    exact ⟨path.space.1,path.space.2.2⟩

theorem Added.occurs (add : Added s q t) (h : Valid s) (k : Bits) (id : Nat) :
    t.Has ⟨k,id⟩ ↔ (k = q ∧ id = s.used) ∨ s.lookup k = some id := by
  cases add with
  | first empty => simp [lookup,read,empty,Has]
  | split root _ path =>
    rw [path.mem,lookup,read,root]
    simp only [Entry.mk.injEq,find_iff (h.shape _ root)]

end Index
end BeeKEMVariants.Dynamic.Directory
