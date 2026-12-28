module

public import Proofs.BeeKEM.Security.LiveHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U : Type} [DecidableEq U] {P : Suite}

structure Group (U : Type) [DecidableEq U] (P : Suite) where
  whole : Sample U P
  inbox : U → View
  sub : ∀ u, inbox u ⊆ whole.seen
  closed : ∀ u, whole.net.dag.Closed (inbox u)
  positive : ∀ i ∈ whole.seen, 0 < i
  mine : ∀ i ∈ whole.seen, i ∈ inbox (whole.ops i).author
  ordered : ∀ i ∈ whole.seen, ∀ j ∈ whole.seen, i < j →
    (whole.ops i).author = (whole.ops j).author → i ∈ whole.net.dag.past j

namespace Group

def create (u : U) (pk : P.PK) (K : Keys P) : Group U P where
  whole := {
    net := ⟨⟨fun _ ↦ ∅, by simp, by simp⟩, u, pk, fun _ ↦ .add u pk⟩
    keys := K
    ops := fun _ ↦ .add u u pk
    seen := ∅
    closed := by simp [DAG.Closed]
    honest := by simp [Network.Honest] }
  inbox _ := ∅
  sub _ := Finset.empty_subset _
  closed _ := by simp [DAG.Closed]
  positive := by simp
  mine := by simp
  ordered := by simp

variable (g : Group U P)

def rank : Nat := nextId g.whole.seen

theorem fresh : g.rank ∉ g.whole.seen := nextId_fresh _

theorem before {i : Nat} (hi : i ∈ g.whole.seen) : i < g.rank := lt_nextId hi

def localSample (u : U) : Sample U P where
  net := g.whole.net
  keys := g.whole.keys
  ops := g.whole.ops
  seen := g.inbox u
  closed := g.closed u
  honest i hi := g.whole.honest i (g.sub u hi)

def tree (u : U) : Tree U P := g.whole.net.materialize (g.inbox u)

def network (a : Action U P) : Network U P where
  dag := grow g.whole.net.dag g.whole.seen (g.inbox a.author) g.whole.closed
    (g.sub a.author) (g.closed a.author)
  creator := g.whole.net.creator
  initial := g.whole.net.initial
  msg i := if i = g.rank then a.send g.whole.keys (g.tree a.author) else g.whole.net.msg i

def actions (a : Action U P) (i : Nat) : Action U P :=
  if i = g.rank then a else g.whole.ops i

variable (a : Action U P)

theorem unchanged : Unchanged g.whole.net (g.network a) g.whole.seen :=
  ⟨rfl, rfl, fun _ hi ↦ parents_old _ _ hi, fun _ hi ↦ ite_eq_right (g.before hi).ne⟩

@[simp] theorem actions_new : g.actions a g.rank = a := ite_eq_left rfl

theorem actions_old {i : Nat} (hi : i ∈ g.whole.seen) : g.actions a i = g.whole.ops i :=
  ite_eq_right (g.before hi).ne

@[simp] theorem past_new : (g.network a).dag.past g.rank = g.inbox a.author :=
  parents_new _ _ _

@[simp] theorem msg_new :
    (g.network a).msg g.rank = a.send g.whole.keys (g.tree a.author) := ite_eq_left rfl

theorem tree_old {i : Nat} (hi : i ∈ g.whole.seen) :
    (g.network a).materialize ((g.network a).dag.past i) =
      g.whole.net.materialize (g.whole.net.dag.past i) := by
  rw [(g.unchanged a).past i hi]
  exact ((g.unchanged a).restrict (g.whole.closed i hi)).materialize

theorem tree_new :
    (g.network a).materialize ((g.network a).dag.past g.rank) = g.tree a.author := by
  rw [g.past_new]
  exact ((g.unchanged a).restrict (g.sub a.author)).materialize

def published (legal : a.Enabled (g.tree a.author)) : Sample U P where
  net := g.network a
  keys := g.whole.keys
  ops := g.actions a
  seen := insert g.rank g.whole.seen
  closed := by
    intro i hi
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [g.past_new]
      exact g.sub _
    · rw [(g.unchanged a).past i hi]
      exact g.whole.closed i hi
  honest := by
    intro i hi
    dsimp only
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [g.tree_new, g.actions_new, g.msg_new]
      exact ⟨legal, rfl⟩
    · rw [g.tree_old a hi, g.actions_old a hi, (g.unchanged a).msg i hi]
      exact g.whole.honest i hi

def advance (u : U) : View :=
  if u = a.author then insert g.rank (g.inbox u) else g.inbox u

theorem inbox_sub (u : U) : g.inbox u ⊆ g.advance a u := by
  unfold advance
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

variable (legal : a.Enabled (g.tree a.author))

def publish : Group U P where
  whole := g.published a legal
  inbox := g.advance a
  sub := by
    intro u i hi
    simp only [advance] at hi
    change i ∈ insert g.rank g.whole.seen
    split at hi
    · exact Finset.insert_subset (Finset.mem_insert_self _ _)
        ((g.sub u).trans (Finset.subset_insert _ _)) hi
    · exact Finset.mem_insert_of_mem (g.sub u hi)
  closed := by
    intro u
    change (g.network a).dag.Closed (g.advance a u)
    unfold advance
    split
    · subst u
      have he : insert g.rank (g.inbox a.author) = (g.network a).dag.atEvent g.rank := by
        rw [DAG.atEvent, g.past_new]
      rw [he]
      exact (g.network a).dag.event_closed g.rank
    · exact (g.unchanged a).closed (g.closed u) (g.sub u)
  positive := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Nat.zero_lt_succ _
    · exact g.positive i hi
  mine := by
    intro i hi
    change i ∈ g.advance a (g.actions a i).author
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [advance]
    · rw [g.actions_old a hi]
      exact g.inbox_sub a _ (g.mine i hi)
  ordered := by
    intro i hi j hj lt same
    change (g.actions a i).author = (g.actions a j).author at same
    change i ∈ (g.network a).dag.past j
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have old := (Finset.mem_insert.mp hi).resolve_left lt.ne
      rw [g.actions_old a old, g.actions_new] at same
      rw [g.past_new, ← same]
      exact g.mine i old
    · have old := (Finset.mem_insert.mp hi).resolve_left (lt.trans (g.before hj)).ne
      rw [g.actions_old a old, g.actions_old a hj] at same
      rw [(g.unchanged a).past j hj]
      exact g.ordered i old j hj lt same

theorem publish_extends : Extends g.whole (g.publish a legal).whole :=
  ⟨fun i hi ↦ ⟨Finset.mem_insert_of_mem hi, (g.unchanged a).msg i hi⟩,
    fun _ _ ↦ rfl, fun _ hi ↦ g.actions_old a hi, (g.unchanged a).past,
    fun _ hi ↦ g.tree_old a hi⟩

@[simp] theorem publish_rank : (g.publish a legal).rank = g.rank + 1 :=
  nextId_insert _

theorem publish_tree : (g.publish a legal).tree a.author =
    a.next g.whole.keys (g.tree a.author) := by
  change (g.network a).materialize (g.advance a a.author) = _
  have he : g.advance a a.author = (g.network a).dag.atEvent g.rank := by
    simp [advance, DAG.atEvent]
  rw [he, Network.at_event, g.tree_new, g.msg_new, Action.apply_send]

theorem publish_other {u : U} (different : u ≠ a.author) :
    (g.publish a legal).tree u = g.tree u := by
  change (g.network a).materialize (g.advance a u) = _
  rw [advance, ite_eq_right different]
  exact ((g.unchanged a).restrict (g.sub u)).materialize

def merge (x : U) (i : Nat) (u : U) : View :=
  if u = x then g.inbox u ∪ g.whole.net.dag.atEvent i else g.inbox u

theorem inbox_merge (x : U) (i : Nat) (u : U) : g.inbox u ⊆ g.merge x i u := by
  unfold merge
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

def receive (x : U) (i : Nat) (hi : i ∈ g.whole.seen) : Group U P where
  whole := g.whole
  inbox := g.merge x i
  sub u := by
    unfold merge
    split
    · exact Finset.union_subset (g.sub u) (g.whole.net.dag.event_subset g.whole.closed hi)
    · exact g.sub u
  closed u := by
    intro j hj
    unfold merge at hj ⊢
    split at hj
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Finset.mem_union.mp hj with hv | hv
      · exact (g.closed u j hv).trans Finset.subset_union_left
      · exact (g.whole.net.dag.event_closed i j hv).trans Finset.subset_union_right
    · rename_i ne
      rw [ite_eq_right ne]
      exact g.closed u j hj
  positive := g.positive
  mine j hj := g.inbox_merge x i _ (g.mine j hj)
  ordered := g.ordered

variable (x : U) (i : Nat) (hi : i ∈ g.whole.seen)

@[simp] theorem receive_whole : (g.receive x i hi).whole = g.whole := rfl

@[simp] theorem receive_rank : (g.receive x i hi).rank = g.rank := rfl

theorem inbox_receive :
    (g.receive x i hi).inbox x = g.inbox x ∪ g.whole.net.dag.atEvent i := by
  change g.merge x i x = _
  simp [merge]

theorem received_mem : i ∈ (g.receive x i hi).inbox x := by
  rw [g.inbox_receive]
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem receive_ready (prior : g.whole.net.dag.past i ⊆ g.inbox x) :
    (g.receive x i hi).inbox x = insert i (g.inbox x) := by
  rw [g.inbox_receive, DAG.atEvent, Finset.union_insert, Finset.union_eq_left.mpr prior]

theorem receive_other {u : U} (different : u ≠ x) :
    (g.receive x i hi).inbox u = g.inbox u := ite_eq_right different

end Group
end Proofs.BeeKEM.Security.Live
