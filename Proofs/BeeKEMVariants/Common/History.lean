module

public import Proofs.BeeKEMVariants.Common.Recovery
public import Proofs.BeeKEM.Security.LiveHistory

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1

variable {U : Type}

structure History (U : Type) where
  seen : View
  dag : DAG
  event : Nat → Event U
  inbox : U → View
  closed : dag.Closed seen
  sub : ∀ x, inbox x ⊆ seen
  localClosed : ∀ x, dag.Closed (inbox x)
  positive : ∀ i ∈ seen, 0 < i
  mine : ∀ i ∈ seen, i ∈ inbox (event i).author
  ordered : Ordered dag event seen

namespace History

variable {g h l : History U} {s : View} {i j : Nat} {x : U}

def empty (creator : U) : History U where
  seen := ∅
  dag := ⟨fun _ ↦ ∅, by simp, by simp⟩
  event _ := .join creator
  inbox _ := ∅
  closed := by simp [DAG.Closed]
  sub _ := Finset.empty_subset _
  localClosed _ := by simp [DAG.Closed]
  positive := by simp
  mine := by simp
  ordered := by simp [Ordered]

def rank (g : History U) : Nat := Security.Live.nextId g.seen

@[simp] theorem empty_rank (creator : U) : (empty creator).rank = 1 := rfl

theorem positive_rank (g : History U) : 0 < g.rank := Nat.zero_lt_succ _

theorem before (g : History U) (hi : i ∈ g.seen) : i < g.rank :=
  Security.Live.lt_nextId hi

@[simp] theorem fresh (g : History U) : g.rank ∉ g.seen :=
  Security.Live.nextId_fresh _

theorem localOrdered (g : History U) (x : U) : Ordered g.dag g.event (g.inbox x) :=
  fun a ha b hb ↦ g.ordered a (g.sub x ha) b (g.sub x hb)

structure Extends (g h : History U) : Prop where
  seen : g.seen ⊆ h.seen
  inbox : ∀ x, g.inbox x ⊆ h.inbox x
  past : ∀ i ∈ g.seen, h.dag.past i = g.dag.past i
  event : ∀ i ∈ g.seen, h.event i = g.event i

namespace Extends

theorem refl (g : History U) : Extends g g :=
  ⟨Finset.Subset.refl _, fun _ ↦ Finset.Subset.refl _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem trans (a : Extends g h) (b : Extends h l) : Extends g l :=
  ⟨a.seen.trans b.seen, fun y ↦ (a.inbox y).trans (b.inbox y),
    fun k hk ↦ (b.past k (a.seen hk)).trans (a.past k hk),
    fun k hk ↦ (b.event k (a.seen hk)).trans (a.event k hk)⟩

theorem atEvent (a : Extends g h) (hi : i ∈ g.seen) :
    h.dag.atEvent i = g.dag.atEvent i := by
  rw [DAG.atEvent, DAG.atEvent, a.past i hi]

theorem closed (a : Extends g h) (sub : s ⊆ g.seen) (hc : g.dag.Closed s) :
    h.dag.Closed s := by
  intro k hk
  rw [a.past k (sub hk)]
  exact hc k hk

theorem structure_eq (a : Extends g h) (sub : s ⊆ g.seen) :
    structuralView h.event s = structuralView g.event s :=
  Finset.filter_congr fun k hk ↦ by rw [a.event k (sub hk)]

private theorem cut_eq {d d' : DAG} (past : ∀ j ∈ s, d'.past j = d.past j) :
    d'.cut s = d.cut s := by
  have cuts : d'.cuts s = d.cuts s := by
    apply Finset.filter_congr
    intro k _
    exact forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦
      forall_congr' fun hb ↦ by rw [past b hb]
  unfold DAG.cut
  split
  · have eq (a b : View) (ha : a.Nonempty) (hb : b.Nonempty) (he : a = b) :
        a.max' ha = b.max' hb := by subst b; rfl
    exact eq _ _ _ _ cuts
  · rfl

private theorem member_congr {d d' : DAG} {v v' : Nat → Event U}
    (past : ∀ j ∈ s, d'.past j = d.past j) (ev : ∀ j ∈ s, v' j = v j) :
    Member d' v' s x ↔ Member d v s x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := d.prior_lt hs
      have prev := ih _ lt (fun j hj ↦ past j (lt.1 hj)) (fun j hj ↦ ev j (lt.1 hj))
      have pr : d'.prior s = d.prior s := by rw [DAG.prior, DAG.prior, cut_eq past]
      have ba : d'.batch s = d.batch s := by rw [DAG.batch, DAG.batch, cut_eq past]
      conv_lhs => rw [Member, dite_eq_left hs]
      conv_rhs => rw [Member, dite_eq_left hs]
      rw [pr, ba, prev]
      apply and_congr
      · apply or_congr Iff.rfl
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [ev j (d.batch_sub s hj)]
      · apply not_congr
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [ev j (d.batch_sub s hj)]
    · conv_lhs => rw [Member, dite_eq_right hs]
      conv_rhs => rw [Member, dite_eq_right hs]

theorem active (a : Extends g h) (sub : s ⊆ g.seen) :
    Active h.dag h.event s x ↔ Active g.dag g.event s x := by
  unfold Active
  rw [a.structure_eq sub]
  apply member_congr
  · intro k hk
    have mem := sub (Finset.mem_filter.mp hk).1
    change structuralView h.event (h.dag.past k) = structuralView g.event (g.dag.past k)
    rw [a.past k mem, a.structure_eq (g.closed k mem)]
  · exact fun k hk ↦ a.event k (sub (Finset.mem_filter.mp hk).1)

theorem active_event (a : Extends g h) (hi : i ∈ g.seen) :
    Active h.dag h.event (h.dag.atEvent i) x ↔ Active g.dag g.event (g.dag.atEvent i) x := by
  rw [a.atEvent hi]
  exact a.active (g.dag.event_subset g.closed hi)

variable [DecidableEq U]

theorem rows_eq (a : Extends g h) (sub : s ⊆ g.seen) :
    rows h.event s x = rows g.event s x :=
  Finset.filter_congr fun k hk ↦ by rw [a.event k (sub hk)]

theorem rows_event (a : Extends g h) (hi : i ∈ g.seen) :
    rows h.event (h.dag.atEvent i) x = rows g.event (g.dag.atEvent i) x := by
  rw [a.atEvent hi, a.rows_eq (g.dag.event_subset g.closed hi)]

theorem source_eq (a : Extends g h) (hi : i ∈ g.seen)
    (old : Active g.dag g.event (g.dag.atEvent i) x)
    (now : Active h.dag h.event (h.dag.atEvent i) x) :
    source now = source old := by
  have eq := a.rows_event (x := x) hi
  exact le_antisymm (source_latest old (eq ▸ source_mem now))
    (source_latest now (eq.symm ▸ source_mem old))

end Extends

section Publish

variable (g : History U) (a : Event U)

def newDag : DAG :=
  Security.Live.grow g.dag g.seen (g.inbox a.author) g.closed (g.sub _) (g.localClosed _)

def posted (j : Nat) : Event U := if j = g.rank then a else g.event j

@[simp] theorem newDag_past : (g.newDag a).past g.rank = g.inbox a.author :=
  Security.Live.parents_new _ _ _

theorem newDag_old (hi : i ∈ g.seen) : (g.newDag a).past i = g.dag.past i :=
  Security.Live.parents_old _ _ hi

@[simp] theorem posted_new : g.posted a g.rank = a := ite_eq_left rfl

theorem posted_old (hi : i ∈ g.seen) : g.posted a i = g.event i :=
  ite_eq_right (g.before hi).ne

variable [DecidableEq U]

def advance (x : U) : View :=
  if x = a.author then insert g.rank (g.inbox x) else g.inbox x

theorem advance_sub (x : U) : g.inbox x ⊆ g.advance a x := by
  unfold advance
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

def publish : History U where
  seen := insert g.rank g.seen
  dag := g.newDag a
  event := g.posted a
  inbox := g.advance a
  closed := by
    intro i hi
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [g.newDag_past]
      exact g.sub _
    · rw [g.newDag_old a hi]
      exact g.closed i hi
  sub := by
    intro x
    unfold advance
    split
    · exact Finset.insert_subset (Finset.mem_insert_self _ _)
        ((g.sub x).trans (Finset.subset_insert _ _))
    · exact (g.sub x).trans (Finset.subset_insert _ _)
  localClosed := by
    intro x
    unfold advance
    split
    · subst x
      have eq : insert g.rank (g.inbox a.author) = (g.newDag a).atEvent g.rank := by
        rw [DAG.atEvent, g.newDag_past]
      rw [eq]
      exact (g.newDag a).event_closed _
    · intro i hi
      rw [g.newDag_old a (g.sub x hi)]
      exact g.localClosed x i hi
  positive := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact g.positive_rank
    · exact g.positive i hi
  mine := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [advance]
    · rw [g.posted_old a hi]
      exact g.advance_sub a _ (g.mine i hi)
  ordered := by
    intro i hi j hj lt same
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have old := (Finset.mem_insert.mp hi).resolve_left lt.ne
      rw [g.posted_old a old, g.posted_new] at same
      rw [g.newDag_past, ← same]
      exact g.mine _ old
    · have old := (Finset.mem_insert.mp hi).resolve_left (lt.trans (g.before hj)).ne
      rw [g.posted_old a old, g.posted_old a hj] at same
      rw [g.newDag_old a hj]
      exact g.ordered _ old _ hj lt same

theorem publish_extends : Extends g (g.publish a) :=
  ⟨Finset.subset_insert _ _, g.advance_sub a, fun _ hi ↦ g.newDag_old a hi,
    fun _ hi ↦ g.posted_old a hi⟩

@[simp] theorem publish_seen : (g.publish a).seen = insert g.rank g.seen := rfl

@[simp] theorem publish_rank : (g.publish a).rank = g.rank + 1 :=
  Security.Live.nextId_insert _

@[simp] theorem publish_card : (g.publish a).seen.card = g.seen.card + 1 :=
  Finset.card_insert_of_notMem g.fresh

@[simp] theorem publish_past : (g.publish a).dag.past g.rank = g.inbox a.author :=
  g.newDag_past a

@[simp] theorem publish_event : (g.publish a).event g.rank = a := g.posted_new a

@[simp] theorem publish_inbox :
    (g.publish a).inbox a.author = insert g.rank (g.inbox a.author) :=
  ite_eq_left rfl

theorem publish_other (ne : x ≠ a.author) : (g.publish a).inbox x = g.inbox x :=
  ite_eq_right ne

theorem publish_slice :
    (g.publish a).dag.atEvent g.rank = (g.publish a).inbox a.author := by
  rw [DAG.atEvent, publish_inbox, publish_past]

end Publish

theorem eq_of_fields (hs : g.seen = h.seen) (hd : g.dag = h.dag)
    (he : g.event = h.event) (hb : g.inbox = h.inbox) : g = h := by
  cases g
  cases h
  simp only at hs hd he hb
  subst_vars
  rfl

section Receive

variable [DecidableEq U] (g : History U) (x : U) (i : Nat)

def merge (u : U) : View :=
  if u = x ∧ i ∈ g.seen then g.inbox u ∪ g.dag.atEvent i else g.inbox u

theorem merge_sub (u : U) : g.inbox u ⊆ g.merge x i u := by
  unfold merge
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

def receive : History U where
  seen := g.seen
  dag := g.dag
  event := g.event
  inbox := g.merge x i
  closed := g.closed
  sub := by
    intro u
    unfold merge
    split
    · rename_i hit
      exact Finset.union_subset (g.sub u) (g.dag.event_subset g.closed hit.2)
    · exact g.sub u
  localClosed := by
    intro u
    unfold merge
    split
    · intro j hj
      rcases Finset.mem_union.mp hj with left | right
      · exact (g.localClosed u j left).trans Finset.subset_union_left
      · exact (g.dag.event_closed i j right).trans Finset.subset_union_right
    · exact g.localClosed u
  positive := g.positive
  mine := fun j hj ↦ g.merge_sub x i _ (g.mine j hj)
  ordered := g.ordered

theorem receive_extends : Extends g (g.receive x i) :=
  ⟨Finset.Subset.refl _, g.merge_sub x i, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem receive_seen : (g.receive x i).seen = g.seen := rfl

@[simp] theorem receive_rank : (g.receive x i).rank = g.rank := rfl

@[simp] theorem receive_dag : (g.receive x i).dag = g.dag := rfl

@[simp] theorem receive_event : (g.receive x i).event = g.event := rfl

theorem receive_inbox (hi : i ∈ g.seen) :
    (g.receive x i).inbox x = g.inbox x ∪ g.dag.atEvent i :=
  ite_eq_left ⟨rfl, hi⟩

theorem receive_mem (hi : i ∈ g.seen) : i ∈ (g.receive x i).inbox x := by
  rw [receive_inbox g x i hi]
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem receive_other {u : U} (ne : u ≠ x) : (g.receive x i).inbox u = g.inbox u :=
  ite_eq_right (fun h ↦ ne h.1)

theorem receive_miss (hi : i ∉ g.seen) : g.receive x i = g := by
  apply eq_of_fields (g := g.receive x i) (h := g) rfl rfl rfl
  funext u
  exact ite_eq_right (fun hit ↦ hi hit.2)

theorem receive_old (hi : i ∈ g.inbox x) : g.receive x i = g := by
  apply eq_of_fields (g := g.receive x i) (h := g) rfl rfl rfl
  funext u
  by_cases eq : u = x
  · subst u
    rw [receive_inbox g x i (g.sub x hi)]
    exact Finset.union_eq_left.mpr (g.dag.event_subset (g.localClosed x) hi)
  · exact g.receive_other x i eq

@[simp] theorem receive_twice : (g.receive x i).receive x i = g.receive x i := by
  by_cases hit : i ∈ g.seen
  · exact (g.receive x i).receive_old x i (g.receive_mem x i hit)
  · rw [g.receive_miss x i hit, g.receive_miss x i hit]

theorem receive_rows (u : U) :
    rows (g.receive x i).event ((g.receive x i).inbox u) u = rows g.event (g.inbox u) u := by
  rw [mine_rows (g.receive x i).sub (g.receive x i).mine, mine_rows g.sub g.mine]
  rfl

end Receive

variable [DecidableEq U]

theorem Extends.latest_inbox (a : Extends g h) (hi : i ∈ g.seen)
    (got : i ∈ h.inbox x) (old : Active g.dag g.event (g.dag.atEvent i) x) :
    latest h.event (h.inbox x ∩ h.dag.atEvent i) x = some (source old) := by
  have now := (a.active_event hi).mpr old
  rw [latest_history (h.localClosed x) got now, a.source_eq hi old now]

theorem publish_rows (g : History U) (a : Event U) (x : U) :
    rows (g.publish a).event ((g.publish a).inbox x) x =
      if a.row = some x then insert g.rank (rows g.event (g.inbox x) x)
      else rows g.event (g.inbox x) x := by
  rw [mine_rows (g.publish a).sub (g.publish a).mine, mine_rows g.sub g.mine]
  have eq := (g.publish_extends a).rows_eq (x := x) (Finset.Subset.refl g.seen)
  rw [publish_seen, rows, Finset.filter_insert, publish_event]
  unfold rows at eq ⊢
  rw [eq]

theorem publish_active (g : History U) (a : Event U) (x : U) :
    Active (g.publish a).dag (g.publish a).event ((g.publish a).dag.atEvent g.rank) x ↔
      (Active g.dag g.event (g.inbox a.author) x ∨ a = .join x) ∧
        ¬ ∃ y, a = .remove y x := by
  have old := (g.publish_extends a).active (x := x) (g.sub a.author)
  by_cases hs : a.structural = true
  · have hr : ((g.publish a).event g.rank).structural = true := by rw [publish_event, hs]
    rw [C1.active_event hr, publish_past, publish_event, old]
  · cases a with
    | grant u z =>
      rw [C1.active_grant (g.publish_event (.grant u z)), publish_past, old]
      simp
    | _ => contradiction

inductive Reachable : History U → Prop where
  | start (u : U) : Reachable (empty u)
  | send {g : History U} (h : Reachable g) (a : Event U) : Reachable (g.publish a)
  | deliver {g : History U} (h : Reachable g) (x : U) (i : Nat) : Reachable (g.receive x i)

theorem Reachable.rank_eq (r : Reachable g) : g.rank = g.seen.card + 1 := by
  induction r with
  | start => rfl
  | send _ a ih => rw [publish_rank, publish_card, ih]
  | deliver _ x i ih => rw [receive_rank, receive_seen, ih]

theorem Reachable.index (r : Reachable g) (hi : i ∈ g.seen) :
    0 < i ∧ i ≤ g.seen.card :=
  ⟨g.positive i hi, Nat.le_of_lt_succ ((g.before hi).trans_eq r.rank_eq)⟩

end History
end Proofs.BeeKEM.Variants.C1
