module

public import Proofs.BeeKEM.PPT.Frontier.Personal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def createOut (M Q : Nat) (pki st : Word) (u : Nat) (xs : Word) : Word :=
  if !hasEvent (left st) && decide (xs = []) then
    let pk := get pki u
    let next := newGroup M Q u pk
    outcome (pair (present next) (right st)) 0 (viewCode ∅)
      (present (labelWord 2 (pair (unaryWord u) pk)))
  else deniedOut st

variable (B : Builder)

def inviteOut (M Q : Nat) (pki g used : Word) (u x : Nat) : Word :=
  let t := userTree B g u
  if treeMember u t && !treeMember x t then
    submit M Q g used u (addMsg x (get pki x)) true
  else deniedOut (pair (present g) used)

def removeOut (M Q : Nat) (g used : Word) (u x : Nat) : Word :=
  let t := userTree B g u
  if treeMember u t && treeMember x t && !decide (u = x) then
    submit M Q g used u (removeMsg x (treeDirect x t)) true
  else deniedOut (pair (present g) used)

variable (S : Setup P bits) (W : Wire P) (z Q : Nat)

def changeCode (used : Finset (User M × Nat)) (a : Public.Change (User M) (P z)) :=
  resultCode S W z Q ⟨(a.state,used), some (.inl a.reply), a.op, a.seen, false⟩

variable (I : Public.Inputs (User M) (P z)) (k : Nat) (g : Public.Group (User M) (P z))
    (lt : g.rank < Q+2) (used : Finset (User M × Nat)) (u x : User M)

theorem createOut_value (s : Option (Public.Group (User M) (P z))) (xs : List (User M)) :
    createOut M Q (publicCode W z I.initial) (stateCode W z Q (s,used)) u.val
        (encList encUnary (xs.map Fin.val)) =
      changeCode S W z Q used (I.process k s (.create u xs)) := by
  simp only [createOut, stateCode, left_pair, right_pair, hasEvent_code, publicCode, get_arr,
    newGroup_value]
  cases s with
  | some _ => cases xs <;> rfl
  | none =>
    cases xs with
    | nil => rfl
    | cons i is =>
      have ne : encList encUnary ((i :: is).map Fin.val) ≠ [] := by
        intro h
        have e : encList encUnary ((i :: is).map Fin.val) = encList encUnary [] := h
        simpa using (encList encUnary).injective e
      simp only [ne, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
      rfl

include lt

theorem inviteOut_value :
    inviteOut B M Q (publicCode W z I.initial) (groupCode W z Q g) (usedCode Q used) u.val x.val =
      changeCode S W z Q used (I.process k (some g) (.add u x)) := by
  have eq : (!((g.tree u).key x).isSome) = ((g.tree u).key x).isNone := by
    cases (g.tree u).key x <;> rfl
  simp only [inviteOut, userTree_value B W z Q g lt.le, treeMember_value, publicCode, get_arr,
    Public.Inputs.process, eq]
  split
  · exact submit_value S W z Q g lt used u (.add x (I.initial x)) true
  · rfl

theorem removeOut_value :
    removeOut B M Q (groupCode W z Q g) (usedCode Q used) u.val x.val =
      changeCode S W z Q used (I.process k (some g) (.remove u x)) := by
  have eq : (!decide (u.val = x.val)) = decide (u ≠ x) := by
    simp only [Fin.val_inj, ne_eq, decide_not]
  simp only [removeOut, userTree_value B W z Q g lt.le, treeMember_value, treeDirect_value,
    Public.Inputs.process, eq]
  split
  · exact submit_value S W z Q g lt used u (.remove x ((g.tree u).direct x)) true
  · rfl

omit lt

@[fun_prop] theorem createOut_time {m q u : A → Nat} {pki st xs : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hpki : ComputableInPolyTime pki enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hxs : ComputableInPolyTime xs enc encBits) :
    ComputableInPolyTime (fun arg ↦ createOut (m arg) (q arg) (pki arg) (st arg) (u arg) (xs arg)
     ) enc encBits := by
  have yes := bool_and' (bool_not.comp (hasEvent_time (left_time hst))) (hxs.decide_eq' (.const []))
  have pk := get_time hpki hu
  have next := newGroup_time hm hq hu pk
  have msg := labelWord_time (.const 2) (pair_time (unaryWord_time hu) pk)
  exact yes.ite (outcome_time (pair_time (present_time next) (right_time hst)) (.const 0)
    (.const _) (present_time msg)) (deniedOut_time hst)

@[fun_prop] theorem inviteOut_time {m q u x : A → Nat} {pki g used : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hpki : ComputableInPolyTime pki enc encBits) (hg : ComputableInPolyTime g enc encBits)
    (hused : ComputableInPolyTime used enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ inviteOut B (m arg) (q arg) (pki arg) (g arg) (used arg) (u arg)
    (x arg)) enc encBits := by
  have t := userTree_time B hg hu
  have yes := bool_and' (treeMember_time hu t) (bool_not.comp (treeMember_time hx t))
  have msg := addMsg_time hx (get_time hpki hx)
  exact yes.ite (submit_time hm hq hg hused hu msg (.const true))
    (deniedOut_time (pair_time (present_time hg) hused))

@[fun_prop] theorem removeOut_time {m q u x : A → Nat} {g used : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hused : ComputableInPolyTime used enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ removeOut B (m arg) (q arg) (g arg) (used arg) (u arg) (x arg)
     ) enc encBits := by
  have t := userTree_time B hg hu
  have yes := bool_and' (bool_and' (treeMember_time hu t) (treeMember_time hx t))
    (bool_not.comp (hu.decide_eq' hx))
  have msg := removeMsg_time hx (treeDirect_time hx t)
  exact yes.ite (submit_time hm hq hg hused hu msg (.const true))
    (deniedOut_time (pair_time (present_time hg) hused))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
