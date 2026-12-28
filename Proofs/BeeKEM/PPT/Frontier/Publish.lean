module

public import Proofs.BeeKEM.PPT.Frontier.Ledger

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

variable {V : Suite}

def repeatTab (n : Nat) (w : Word) : Word := tab n fun _ ↦ w

def writeTab (n : Nat) (g : Word) (i : Nat) (w : Word) : Word :=
  tab n fun j ↦ if j = i then w else get g j

def enterId (Q : Nat) (v : Word) (i : Nat) : Word :=
  collectView Q fun j ↦ decide (j = i) || inView v j

def combineSeen (Q : Nat) (v : Word) (i : Nat) (dg : Word) : Word :=
  collectView Q fun j ↦ inView v j || decide (j = i) || inView (get dg i) j

def moreEdges (Q : Nat) (dg seen : Word) (i : Nat) (v : Word) : Word :=
  tab (Q+2) fun j ↦ if j = i then v else if inView seen j then get dg j else viewCode ∅

@[fun_prop] theorem repeatTab_time {n : A → Nat} {w : A → Word}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ repeatTab (n x) (w x)) enc encBits := by
  exact tab_time (f := fun x _ ↦ w x) hn (hw.comp (ComputableInPolyTime.fst enc encUnary))

@[fun_prop] theorem writeTab_time {n i : A → Nat} {g w : A → Word}
    (hn : ComputableInPolyTime n enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ writeTab (n x) (g x) (i x) (w x)) enc encBits := by
  unfold writeTab
  apply tab_time hn
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact (j.decide_eq' (hi.comp p)).ite_decide (hw.comp p) (get_time (hg.comp p) j)

@[fun_prop] theorem enterId_time {q i : A → Nat} {v : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hv : ComputableInPolyTime v enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ enterId (q x) (v x) (i x)) enc encBits := by
  unfold enterId
  apply collectView_time hq
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact bool_or' (j.decide_eq' (hi.comp p)) (inView_time (hv.comp p) j)

@[fun_prop] theorem combineSeen_time {q i : A → Nat} {v dg : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hv : ComputableInPolyTime v enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hdg : ComputableInPolyTime dg enc encBits) :
    ComputableInPolyTime (fun x ↦ combineSeen (q x) (v x) (i x) (dg x)) enc encBits := by
  unfold combineSeen
  apply collectView_time hq
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact bool_or' (bool_or' (inView_time (hv.comp p) j) (j.decide_eq' (hi.comp p)))
    (inView_time ((get_time hdg hi).comp p) j)

@[fun_prop] theorem moreEdges_time {q i : A → Nat} {dg seen v : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hdg : ComputableInPolyTime dg enc encBits)
    (hseen : ComputableInPolyTime seen enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ moreEdges (q x) (dg x) (seen x) (i x) (v x)) enc encBits := by
  unfold moreEdges
  apply tab_time (unary_add' hq (.const 2))
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact (j.decide_eq' (hi.comp p)).ite_decide (hv.comp p)
    ((inView_time (hseen.comp p) j).ite (get_time (hdg.comp p) j) (.const _))

theorem enterId_value {s : View} {i : Nat} (hi : i < Q+2) (bound : ∀ j ∈ s, j < Q+2) :
    enterId Q (viewCode s) i = viewCode (insert i s) := by
  apply collectView_value
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hi
    · exact bound j h
  · intro j _
    simp [inView_value]

theorem combineSeen_value {s : View} (g : DAG) {i : Nat} (hi : i < Q+2)
    (bound : ∀ j ∈ s, j < Q+2) :
    combineSeen Q (viewCode s) i (dagCode Q g) = viewCode (s ∪ g.atEvent i) := by
  apply collectView_value
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact bound j h
    rcases Finset.mem_insert.mp h with rfl | e
    · exact hi
    · exact (g.ranked e).trans hi
  · intro j _
    simp [get_dagCode_of_lt g hi, inView_value, DAG.atEvent, or_assoc, or_comm]

def newGroup (M Q x : Nat) (pk : Word) : Word :=
  ledger x pk 1 (viewCode ∅) (repeatTab (Q+2) (viewCode ∅))
    (repeatTab (Q+2) (unaryWord x)) (repeatTab (Q+2) (addMsg x pk))
    (repeatTab (M+1) (viewCode ∅))

def publishMsg (M Q : Nat) (g : Word) (u : Nat) (msg : Word) : Word :=
  let i := eventId g
  let v := get (inboxes g) u
  ledger (founder g) (originKey g) (i+1) (enterId Q (seenIds g) i)
    (moreEdges Q (edges g) (seenIds g) i v)
    (writeTab (Q+2) (authors g) i (unaryWord u))
    (writeTab (Q+2) (messages g) i msg)
    (writeTab (M+1) (inboxes g) u (enterId Q v i))

def receiveMsg (M Q : Nat) (g : Word) (x i : Nat) : Word :=
  let v := combineSeen Q (get (inboxes g) x) i (edges g)
  ledger (founder g) (originKey g) (eventId g) (seenIds g)
    (edges g) (authors g) (messages g) (writeTab (M+1) (inboxes g) x v)

@[fun_prop] theorem addMsg_time {u : A → Nat} {pk : A → Word}
    (hu : ComputableInPolyTime u enc encUnary) (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ addMsg (u x) (pk x)) enc encBits := by
  exact pair_time (.const _) (pair_time (unaryWord_time hu) hpk)

@[fun_prop] theorem removeMsg_time {u : A → Nat} {old : A → Word}
    (hu : ComputableInPolyTime u enc encUnary) (hold : ComputableInPolyTime old enc encBits) :
    ComputableInPolyTime (fun x ↦ removeMsg (u x) (old x)) enc encBits := by
  exact pair_time (.const _) (pair_time (unaryWord_time hu) hold)

@[fun_prop] theorem updateMsg_time {u : A → Nat} {patch old : A → Word}
    (hu : ComputableInPolyTime u enc encUnary) (hpatch : ComputableInPolyTime patch enc encBits)
    (hold : ComputableInPolyTime old enc encBits) :
    ComputableInPolyTime (fun x ↦ updateMsg (u x) (patch x) (old x)) enc encBits := by
  exact pair_time (.const _) (pair_time (unaryWord_time hu) (pair_time hpatch hold))

@[fun_prop] theorem newGroup_time {m q u : A → Nat} {pk : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x ↦ newGroup (m x) (q x) (u x) (pk x)) enc encBits := by
  unfold newGroup
  fun_prop

@[fun_prop] theorem publishMsg_time {m q u : A → Nat} {g msg : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x ↦ publishMsg (m x) (q x) (g x) (u x) (msg x)) enc encBits := by
  unfold publishMsg
  fun_prop

@[fun_prop] theorem receiveMsg_time {m q u i : A → Nat} {g : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ receiveMsg (m x) (q x) (g x) (u x) (i x)) enc encBits := by
  unfold receiveMsg
  fun_prop

variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))

theorem newGroup_value (x : User M) (pk : (P z).PK) :
    newGroup M Q x.val (W.pk z pk) = groupCode W z Q (Public.Group.create x pk) := by
  unfold newGroup groupCode
  congr 1
  exact tab_eq fun _ ↦ rfl

theorem seen_bound (g : Public.Group (User M) V) (le : g.rank ≤ Q+2) :
    ∀ i ∈ g.seen, i < Q+2 := fun _ h ↦ (lt_nextId h).trans_le le

theorem inbox_bound (g : Public.Group (User M) V) (le : g.rank ≤ Q+2) (x : User M) :
    ∀ i ∈ g.inbox x, i < Q+2 := fun _ h ↦ seen_bound Q g le _ (g.sub x h)

theorem receiveMsg_value (x : User M) {i : Nat} (hi : i ∈ g.seen) (le : g.rank ≤ Q+2) :
    receiveMsg M Q (groupCode W z Q g) x.val i = groupCode W z Q (g.receive x i hi) := by
  simp only [receiveMsg, founder_value, originKey_value, eventId_value, seenIds_value,
    edges_value, authors_value, messages_value, inboxes_value, inboxCode, get_arr,
    combineSeen_value g.net.dag (seen_bound Q g le i hi) (inbox_bound Q g le x)]
  rw [groupCode]
  congr 1
  unfold writeTab inboxCode
  apply tab_eq
  intro y
  simp only [get_arr, Fin.val_inj]
  change _ = viewCode (g.merge x i y)
  by_cases e : y = x
  · subst y
    simp [Public.Group.merge]
  simp [Public.Group.merge,e]

theorem publishMsg_value (u : User M) (msg : Message (User M) (P z)) (lt : g.rank < Q+2) :
    publishMsg M Q (groupCode W z Q g) u.val (msgCode W z msg) =
      groupCode W z Q (g.publish u msg) := by
  simp only [publishMsg, founder_value, originKey_value, eventId_value, seenIds_value,
    edges_value, authors_value, messages_value, inboxes_value, inboxCode, get_arr,
    enterId_value lt (seen_bound Q g lt.le), enterId_value lt (inbox_bound Q g lt.le u)]
  rw [groupCode]
  congr 1
  · exact (nextId_insert g.seen).symm
  · apply eq_tab
    intro i hi
    simp only [get_dagCode_of_lt g.net.dag hi, inView_value,
      Public.Group.publish, Public.Group.network, grow, parents, Public.Group.rank, decide_eq_true_eq]
    split_ifs <;> rfl
  · apply eq_tab
    intro i hi
    rw [authorCode, get_tab hi]
    simp only [Public.Group.publish]
    split <;> rfl
  · apply eq_tab
    intro i hi
    rw [get_msgArray W z Q g.net hi]
    simp only [Public.Group.publish, Public.Group.network]
    split <;> rfl
  · unfold writeTab inboxCode
    apply tab_eq
    intro y
    simp only [get_arr, Fin.val_inj]
    by_cases eq : y = u
    · subst y
      simp [Public.Group.publish, Public.Group.advance]
    simp [Public.Group.publish, Public.Group.advance, eq]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
