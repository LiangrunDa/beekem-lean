module

public import Proofs.BeeKEM.Security.LiveAgreement

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

def entry (y : Sample U P) (i : Nat) : Entry U P :=
  ⟨i,(y.ops i).author,y.net.dag.past i,y.net.msg i⟩

def Posted (y : Sample U P) (z : State U Ω P) (c : Nat) (e : Entry U P) : Prop :=
  e.id ∈ y.seen ∧ e = entry y e.id ∧ ∃ g, z.group = some g ∧ g.index e.author c = some e.id ∧
    g.tree e.author = tree y e.id ∧ (g.tree e.author).secret g.whole.keys = output y e.id

theorem posted (ω : Ω) (a : Action U P) (legal : a.Enabled (g.tree a.author))
    (h : Extends (g.publish a legal).whole y) :
    Posted y ⟨ω,some (g.publish a legal)⟩ (g.count a.author + 1)
      ((g.publish a legal).entry g.rank) := by
  let p := g.publish a legal
  have hi : g.rank ∈ p.whole.seen := Finset.mem_insert_self _ _
  have hv := (h.retained g.rank hi).1
  have eq : p.entry g.rank = entry y g.rank := by
    rw [entry,h.past _ hi,h.op _ hi,(h.retained _ hi).2]
    rfl
  have same : (p.entry g.rank).author = a.author := by
    rw [show p = _ from rfl, g.publish_entry]
  have keyed : p.tree a.author = tree y g.rank := by
    rw [← unchanged h hi,tree,Network.historical_next p.whole.closed p.whole.honest hi]
    change (g.publish a legal).tree a.author = (g.actions a g.rank).next g.whole.keys
      ((g.network a).materialize ((g.network a).dag.past g.rank))
    rw [g.publish_tree,g.actions_new,g.tree_new]
  refine ⟨hv,eq,p,rfl,?_,?_,?_⟩
  · rw [same]
    exact g.index_publish_new a legal
  · rw [same]
    exact keyed
  · rw [same,keyed,output,← h.keys _ hi,tree,Network.historical_next y.closed y.honest hv]
    exact Action.secret_next (y.honest _ hv).1

theorem ordered (h : Extends g.whole y) (hi : i ∈ g.whole.seen)
    (prior : g.inbox x ⊆ g.whole.net.dag.past i) :
    (g.receive x i hi).tree x = tree y i := by
  rw [← unchanged h hi,tree,Network.historical,
    Finset.inter_eq_right.mpr (g.whole.net.dag.event_subset g.whole.closed hi),
    Group.tree,g.inbox_receive,Finset.union_eq_right.mpr
      (show g.inbox x ⊆ g.whole.net.dag.atEvent i from prior.trans (Finset.subset_insert _ _))]
  rfl

theorem process (h : Extends g.whole y) (ok : Checks y) (hi : i ∈ g.whole.seen)
    (prior : g.inbox x = g.whole.net.dag.past i)
    {p : P.PK} (key : (g.tree x).key x = some p) (other : x ≠ (y.ops i).author) :
    processMessage (g.tree x) (g.whole.net.msg i) x (g.whole.keys.sk p) =
      (tree y i,output y i) := by
  have hv := (h.retained i hi).1
  have equal : g.tree x = y.net.materialize (y.net.dag.past i) := by
    rw [Group.tree,prior,h.tree i hi]
  rw [equal] at key ⊢
  rw [← (h.retained i hi).2,← h.keys i hi,tree,
    Network.historical_next y.closed y.honest hv,output]
  exact ok.correct.process i hv x p key other

def Delivered (y : Sample U P) (k : Nat) (s z : State U Ω P) (u : U) (c : Nat)
    (x : U) (i : Nat) : Prop :=
  ∃ g : Group U P, ∃ hi : i ∈ g.whole.seen,
    s.group = some g ∧ g.index u c = some i ∧ g.ready x i = true ∧
    let p := g.receive x i hi
    z.group = some p ∧ i ∉ g.inbox x ∧ p.inbox x = g.inbox x ∪ g.whole.net.dag.atEvent i ∧
      (p.tree x).Member x ∧ p.ready x i = false ∧
      p.whole.net.historical (p.inbox x) i = tree y i ∧ p.decrypt x i k = expected p y k x i ∧
      (g.inbox x ⊆ g.whole.net.dag.past i → p.tree x = tree y i) ∧
      (g.inbox x = g.whole.net.dag.past i → ∀ p, (g.tree x).key x = some p →
        x ≠ (y.ops i).author →
          processMessage (g.tree x) (g.whole.net.msg i) x (g.whole.keys.sk p) =
            (tree y i,output y i))

theorem delivered (ω : Ω) {u : U} {c : Nat} (idx : g.index u c = some i)
    (ready : g.ready x i = true) (h : Extends g.whole y) (ok : Checks y) :
    Delivered y k ⟨ω,some g⟩ ⟨ω,some (g.receive x i (Group.index_sound idx).1)⟩ u c x i := by
  have hi := (Group.index_sound idx).1
  obtain ⟨fresh,member,_⟩ := (g.ready_iff x i).mp ready
  have seen := g.received_mem x i hi
  refine ⟨g,hi,rfl,idx,ready,rfl,fresh,g.inbox_receive _ _ _,?_,g.no_duplicate x i hi,
    in_history (g := g.receive x i hi) h seen,recover (g := g.receive x i hi) h ok seen,
    ordered h hi,fun eq _ key other ↦ process h ok hi eq key other⟩
  rw [Group.tree,g.inbox_receive]
  exact member

end Proofs.BeeKEM.Security.Live.Agreement
