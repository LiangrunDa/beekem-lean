module

public import Proofs.BeeKEM.PPT.Frontier.Issue

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def deniedOut (st : Word) := outcome st 0 (viewCode ∅) (present (labelWord 1 []))

def isInvitation (msg : Word) (x : Nat) : Bool :=
  decide ((left msg).length = 0) && decide ((left (right msg)).length = x)

def viewSubset (v w : Word) : Bool := (viewRead v).all (inView w)

theorem viewSubset_value (v w : View) :
    viewSubset (viewCode v) (viewCode w) = decide (v ⊆ w) := by
  rw [Bool.eq_iff_iff, viewSubset, viewRead_value, List.all_eq_true, decide_eq_true_eq]
  simp only [Finset.mem_sort, inView_iff]
  exact ⟨fun h _ ↦ h _, fun h _ hx ↦ h hx⟩

variable (B : Builder)

def invites (Q : Nat) (g : Word) (x i : Nat) : Bool :=
  isInvitation (get (messages g) i) x &&
  (viewRead (get (edges g) i)).all fun j ↦
    !treeMember x (eventTree B Q g j) || inView (get (inboxes g) x) j

def canDeliver (Q : Nat) (g : Word) (x i : Nat) : Bool :=
  let v := get (inboxes g) x
  let merged := renderTree B g (combineSeen Q v i (edges g))
  !inView v i && treeMember x merged &&
    (viewSubset (get (edges g) i) v || invites B Q g x i)

def deliverOut (M Q : Nat) (g used : Word) (u : Nat) (ctr : Word) (x : Nat) : Word :=
  let event := findEvent g u ctr
  let i := foundId event
  if hasEvent event && canDeliver B Q g x i then
    let next := receiveMsg M Q g x i
    outcome (pair (present next) used) i (get (inboxes next) x)
      (present (labelWord 4 (unaryWord i)))
  else deniedOut (pair (present g) used)

section

variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z)) (x : User M)

theorem invites_value {i : Nat} (hi : i < Q+2) :
    invites B Q (groupCode W z Q g) x.val i = g.invited x i := by
  rw [invites, messages_value, get_msgArray W z Q _ hi, edges_value,
    get_dagCode_of_lt g.net.dag hi, viewRead_value, inboxes_user, Public.Group.invited]
  cases g.net.msg i with
  | remove | update =>
    simp only [isInvitation, msgCode, removeMsg, updateMsg, left_pair, right_pair, encUnary_apply,
      List.length_replicate]
    rfl
  | add y pk =>
    simp only [isInvitation, msgCode, addMsg, left_pair, right_pair, encUnary_apply,
      List.length_replicate, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj, List.all_eq_true,
      Finset.mem_sort]
    refine and_congr (eq_comm) (forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_)
    rw [eventTree_value B W z Q g ((g.net.dag.ranked hj).trans hi), treeMember_value]
    simp [inView_iff, imp_iff_not_or]

theorem canDeliver_value (le : g.rank ≤ Q+2) {i : Nat} (seen : i ∈ g.seen) :
    canDeliver B Q (groupCode W z Q g) x.val i = g.ready x i := by
  have hi := seen_bound Q g le i seen
  have sub := Finset.union_subset (g.sub x) (g.net.dag.event_subset g.closed seen)
  have closed : g.net.dag.Closed (g.inbox x ∪ g.net.dag.atEvent i) := by
    intro j hj
    rcases Finset.mem_union.mp hj with a|a
    · exact (g.localClosed x j a).trans Finset.subset_union_left
    exact (g.net.dag.event_closed i j a).trans Finset.subset_union_right
  simp only [canDeliver, inboxes_user, edges_value, combineSeen_value g.net.dag hi
    (inbox_bound Q g le x), renderTree_value B W z Q g _ closed
    (fun j h ↦ seen_bound Q g le j (sub h)), treeMember_value, get_dagCode_of_lt g.net.dag hi,
    viewSubset_value, invites_value B W z Q g x hi, Public.Group.ready, Public.Group.merge,
    ite_true, inView_value, decide_not]

theorem deliverOut_value (S : Setup P bits) (le : g.rank ≤ Q+2)
    (used : Finset (User M × Nat)) (u : User M) (c : Nat) :
    let a := g.deliver u c x
    deliverOut B M Q (groupCode W z Q g) (usedCode Q used) u.val (encNat c) x.val =
      resultCode S W z Q ⟨(a.state,used), some (.inl a.reply), a.op,a.seen,false⟩ := by
  simp only [deliverOut, findEvent_value W z Q g u le, hasEvent_value, foundId_value,
    Public.Group.deliver]
  cases e : g.index u c with
  | none => rfl
  | some i =>
    have hi := (event_limits e).1
    simp only [Option.isSome_some, Bool.true_and, Option.getD_some,
      canDeliver_value B W z Q g x le hi, dite_eq_left hi, receiveMsg_value W z Q g x hi le,
      inboxes_user]
    split <;> rfl

end

@[fun_prop] theorem deniedOut_time {st : A → Word}
    (hst : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun arg ↦ deniedOut (st arg)) enc encBits := by
  unfold deniedOut
  fun_prop

@[fun_prop] theorem isInvitation_time {msg : A → Word} {x : A → Nat}
    (hmsg : ComputableInPolyTime msg enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ isInvitation (msg arg) (x arg)) enc encBool :=
  bool_and' ((length_bits.comp (left_time hmsg)).decide_eq' (.const 0))
    ((length_bits.comp (left_time (right_time hmsg))).decide_eq' hx)

@[fun_prop] theorem viewSubset_time {v w : A → Word}
    (hv : ComputableInPolyTime v enc encBits) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun arg ↦ viewSubset (v arg) (w arg)) enc encBool := by
  have one := inView_time (ComputableInPolyTime.fst encBits encUnary)
    (ComputableInPolyTime.snd encBits encUnary)
  exact allWith one hw (viewRead_time hv)

@[fun_prop] theorem invites_time {q x i : A → Nat} {g : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun arg ↦ invites B (q arg) (g arg) (x arg) (i arg)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have t := eventTree_time B (hq.comp p) (hg.comp p) j
  have yes := inView_time ((get_time (inboxes_time hg) hx).comp p) j
  have check := bool_or' (bool_not.comp (treeMember_time (hx.comp p) t)) yes
  exact bool_and' (isInvitation_time (get_time (messages_time hg) hi) hx)
    (allWith check id' (viewRead_time (get_time (edges_time hg) hi)))

@[fun_prop] theorem canDeliver_time {q x i : A → Nat} {g : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun arg ↦ canDeliver B (q arg) (g arg) (x arg) (i arg)) enc encBool := by
  have v := get_time (inboxes_time hg) hx
  have t := renderTree_time B hg (combineSeen_time hq v hi (edges_time hg))
  have ok := viewSubset_time (get_time (edges_time hg) hi) v
  exact bool_and' (bool_and' (bool_not.comp (inView_time v hi)) (treeMember_time hx t))
    (bool_or' ok (invites_time B hq hg hx hi))

@[fun_prop] theorem deliverOut_time {m q u x : A → Nat} {g used ctr : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hused : ComputableInPolyTime used enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hctr : ComputableInPolyTime ctr enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ deliverOut B (m arg) (q arg) (g arg) (used arg)
      (u arg) (ctr arg) (x arg)) enc encBits := by
  have event := findEvent_time hg hu hctr
  have i := foundId_time event
  have next := receiveMsg_time hm hq hg hx i
  have yes := bool_and' (hasEvent_time event) (canDeliver_time B hq hg hx i)
  have ret := present_time (labelWord_time (.const 4) (unaryWord_time i))
  have good := outcome_time (pair_time (present_time next) hused) i
    (get_time (inboxes_time next) hx) ret
  exact yes.ite good (deniedOut_time (pair_time (present_time hg) hused))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
