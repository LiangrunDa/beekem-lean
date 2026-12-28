module

public import Proofs.BeeKEM.PPT.Frontier.Channel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

structure Builder where
  run : Nat → Word → Word → Word → Word → Word
  time : ∀ {A : Type} {enc : A ↪ Word} {u : A → Nat} {p m g v : A → Word},
    ComputableInPolyTime u enc encUnary → ComputableInPolyTime p enc encBits →
    ComputableInPolyTime m enc encBits → ComputableInPolyTime g enc encBits →
    ComputableInPolyTime v enc encBits →
    ComputableInPolyTime (fun x ↦ run (u x) (p x) (m x) (g x) (v x)) enc encBits
  value : ∀ {P : Nat → Suite} (W : Wire P) (z : Nat) {M Q : Nat}
    (N : Network (User M) (P z)) (s : View), N.dag.Closed s → (∀ i ∈ s, i < Q+2) →
      run N.creator.val (W.pk z N.initial) (msgArray W z Q N) (dagCode Q N.dag) (viewCode s) =
        treeCode W z (N.materialize s)

variable (B : Builder)

def renderTree (g v : Word) : Word :=
  B.run (founder g) (originKey g) (messages g) (edges g) v

def userTree (g : Word) (u : Nat) : Word := renderTree B g (get (inboxes g) u)

def eventTree (Q : Nat) (g : Word) (i : Nat) : Word :=
  renderTree B g (enterId Q (get (edges g) i) i)

def priorTree (g : Word) (i : Nat) : Word := renderTree B g (get (edges g) i)

@[fun_prop] theorem renderTree_time {g v : A → Word}
    (hg : ComputableInPolyTime g enc encBits) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ renderTree B (g x) (v x)) enc encBits := B.time (founder_time hg) (originKey_time hg) (messages_time hg) (edges_time hg) hv

@[fun_prop] theorem userTree_time {g : A → Word} {u : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x ↦ userTree B (g x) (u x)) enc encBits := by
  unfold userTree
  fun_prop

@[fun_prop] theorem eventTree_time {q i : A → Nat} {g : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ eventTree B (q x) (g x) (i x)) enc encBits := by
  unfold eventTree
  fun_prop

@[fun_prop] theorem priorTree_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ priorTree B (g x) (i x)) enc encBits := by
  unfold priorTree
  fun_prop

variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))

theorem renderTree_value (s : View) (closed : g.net.dag.Closed s) (bound : ∀ i ∈ s, i < Q+2) :
    renderTree B (groupCode W z Q g) (viewCode s) = treeCode W z (g.net.materialize s) := by
  rw [renderTree, founder_value, originKey_value, messages_value, edges_value]
  exact B.value W z g.net s closed bound

theorem userTree_value (le : g.rank ≤ Q+2) (x : User M) :
    userTree B (groupCode W z Q g) x.val = treeCode W z (g.tree x) := by
  rw [userTree, inboxes_user]
  exact renderTree_value B W z Q g _ (g.localClosed x) (inbox_bound Q g le x)

theorem eventTree_value {i : Nat} (hi : i < Q+2) :
    eventTree B Q (groupCode W z Q g) i = treeCode W z (g.net.materialize (g.net.dag.atEvent i)) := by
  rw [eventTree, edges_value, get_dagCode_of_lt g.net.dag hi,
    enterId_value hi (fun _ h ↦ (g.net.dag.ranked h).trans hi)]
  apply renderTree_value B W z Q g _ (g.net.dag.event_closed i)
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact hi
  exact (g.net.dag.ranked h).trans hi

theorem priorTree_value {i : Nat} (hi : i < Q+2) :
    priorTree B (groupCode W z Q g) i = treeCode W z (g.net.materialize (g.net.dag.past i)) := by
  rw [priorTree, edges_value, get_dagCode_of_lt g.net.dag hi]
  exact renderTree_value B W z Q g _ (g.net.dag.past_closed i)
    (fun _ h ↦ (g.net.dag.ranked h).trans hi)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
