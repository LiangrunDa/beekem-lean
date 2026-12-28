module

public import Proofs.BeeKEM.Security.LiveTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

structure Inputs (U : Type) (P : Suite) where
  initial : U → P.PK
  patch : U → Nat → Tree U P → Patch P
  compromise : U → List P.PK → List (P.PK × P.SK)

structure Root (U : Type) (P : Suite) where
  author : U
  op : Nat
  tree : Tree U P

structure Group (U : Type) (P : Suite) where
  net : Network U P
  seen : View
  author : Nat → U
  inbox : U → View
  closed : net.dag.Closed seen
  sub : ∀ u, inbox u ⊆ seen
  localClosed : ∀ u, net.dag.Closed (inbox u)

abbrev State (U : Type) (P : Suite) := Controller.State U (Option (Group U P))

variable {U : Type} {P : Suite}

def graph (s : State U P) : DAG :=
  s.1.elim ⟨fun _ ↦ ∅, by simp, by simp⟩ fun g ↦ g.net.dag

namespace Group

def create (u : U) (p : P.PK) : Group U P where
  net := ⟨⟨fun _ ↦ ∅, by simp, by simp⟩, u, p, fun _ ↦ .add u p⟩
  seen := ∅
  author _ := u
  inbox _ := ∅
  closed := by simp [DAG.Closed]
  sub _ := Finset.empty_subset _
  localClosed _ := by simp [DAG.Closed]

variable (g : Group U P)

def rank : Nat := nextId g.seen

def entry (i : Nat) : Entry U P := ⟨i, g.author i, g.net.dag.past i, g.net.msg i⟩

def history (u : U) : List (Entry U P) := ((g.inbox u).sort (· ≤ ·)).map g.entry

variable [DecidableEq U]

def tree (u : U) : Tree U P := g.net.materialize (g.inbox u)

def sent (u : U) : List Nat :=
  ((g.seen.filter fun i ↦ g.author i = u).sort (· ≥ ·)).reverse

def base (u : U) : Nat := if u = g.net.creator then 1 else 0

def count (u : U) : Nat := g.base u + (g.sent u).length

def index (u : U) (c : Nat) : Option Nat :=
  if g.base u < c then (g.sent u)[c - g.base u - 1]? else none

variable (u : U) (msg : Message U P)

def network : Network U P where
  dag := grow g.net.dag g.seen (g.inbox u) g.closed (g.sub u) (g.localClosed u)
  creator := g.net.creator
  initial := g.net.initial
  msg i := if i = g.rank then msg else g.net.msg i

omit [DecidableEq U] in
theorem unchanged : Unchanged g.net (g.network u msg) g.seen :=
  ⟨rfl, rfl, fun _ hi ↦ parents_old _ _ hi,
    fun _ hi ↦ ite_eq_right (lt_nextId hi).ne⟩

def advance (x : U) : View :=
  if x = u then insert g.rank (g.inbox x) else g.inbox x

def publish : Group U P where
  net := g.network u msg
  seen := insert g.rank g.seen
  author i := if i = g.rank then u else g.author i
  inbox := g.advance u
  closed := by
    intro i hi
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change parents g.net.dag g.seen (g.inbox u) (nextId g.seen) ⊆ _
      rw [parents_new]
      exact g.sub u
    · rw [(g.unchanged u msg).past i hi]
      exact g.closed i hi
  sub := by
    intro x
    unfold advance
    split
    · exact Finset.insert_subset_insert _ (g.sub x)
    · exact (g.sub x).trans (Finset.subset_insert _ _)
  localClosed := by
    intro x
    unfold advance
    split
    · subst x
      have eq : insert g.rank (g.inbox u) = (g.network u msg).dag.atEvent g.rank := by
        change _ = insert g.rank (parents g.net.dag g.seen (g.inbox u) (nextId g.seen))
        rw [parents_new]
      rw [eq]
      exact (g.network u msg).dag.event_closed _
    · exact (g.unchanged u msg).closed (g.localClosed x) (g.sub x)

variable (x : U) (i : Nat)

def merge (z : U) : View :=
  if z = x then g.inbox z ∪ g.net.dag.atEvent i else g.inbox z

def invited : Bool :=
  match g.net.msg i with
  | .add y _ => decide (x = y) && decide (∀ j ∈ g.net.dag.past i,
      ((g.net.materialize (g.net.dag.atEvent j)).key x).isSome = true → j ∈ g.inbox x)
  | _ => false

def ready : Bool :=
  decide (i ∉ g.inbox x) &&
  ((g.net.materialize (g.merge x i x)).key x).isSome &&
  (decide (g.net.dag.past i ⊆ g.inbox x) || g.invited x i)

def receive (hi : i ∈ g.seen) : Group U P where
  net := g.net
  seen := g.seen
  author := g.author
  inbox := g.merge x i
  closed := g.closed
  sub z := by
    unfold merge
    split
    · exact Finset.union_subset (g.sub z) (g.net.dag.event_subset g.closed hi)
    · exact g.sub z
  localClosed z := by
    intro j hj
    unfold merge at hj ⊢
    split at hj
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Finset.mem_union.mp hj with hv | hv
      · exact (g.localClosed z j hv).trans Finset.subset_union_left
      · exact (g.net.dag.event_closed i j hv).trans Finset.subset_union_right
    · rename_i ne
      rw [ite_eq_right ne]
      exact g.localClosed z j hj

def root (c : Nat) : Option (Root U P) :=
  (g.index u c).bind fun j ↦
    if j ∈ g.seen ∧ g.author j = u ∧ g.net.isUpdate j = true then
      some ⟨u, j, g.net.materialize (g.net.dag.past j)⟩
    else none

end Group

end Proofs.BeeKEM.Security.Live.Public
