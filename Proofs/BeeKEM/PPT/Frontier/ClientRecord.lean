module

public import Proofs.BeeKEM.PPT.Frontier.ClientGame
public import Proofs.BeeKEM.PPT.Frontier.Delivery
public import Proofs.BeeKEM.PPT.Frontier.LedgerSize
public import Proofs.BeeKEM.PPT.Frontier.InspectLog

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def publicCache (W : Wire P) (z Q : Nat) (g : Veil.Cache (User M) (P z)) : Word :=
  maybeCode (groupCode W z Q) g

def change (next : Word) (op : Nat) (seen : Word) : Word := pair next (pair (unaryWord op) seen)

def accepted (B : Builder) (M Q : Nat) (g : Word) (u : Nat) (ctr : Word) (x : Nat) : Word :=
  let event := findEvent g u ctr
  let i := foundId event
  if hasEvent event && canDeliver B Q g x i then
    let next := receiveMsg M Q g x i
    change (present next) i (get (inboxes next) x)
  else change (present g) 0 (viewCode ∅)

@[fun_prop] theorem change_time {st seen : A → Word} {op : A → Nat}
    (hs : ComputableInPolyTime st enc encBits) (ho : ComputableInPolyTime op enc encUnary)
    (hv : ComputableInPolyTime seen enc encBits) :
    ComputableInPolyTime (fun x ↦ change (st x) (op x) (seen x)) enc encBits :=
  pair_time hs (pair_time (unaryWord_time ho) hv)

variable (B : Builder)

@[fun_prop] theorem accepted_time {m q u x : A → Nat} {g ctr : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hctr : ComputableInPolyTime ctr enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ accepted B (m a) (q a) (g a) (u a) (ctr a) (x a))
      enc encBits := by
  have event := findEvent_time hg hu hctr
  have i := foundId_time event
  have next := receiveMsg_time hm hq hg hx i
  have yes := bool_and' (hasEvent_time event) (canDeliver_time B hq hg hx i)
  exact yes.ite (change_time (present_time next) i (get_time (inboxes_time next) hx))
    (change_time (present_time hg) (.const 0) (.const (viewCode ∅)))

theorem accepted_value (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))
    (le : g.rank ≤ Q+2) (u : User M) (c : Nat) (x : User M) :
    let a := g.deliver u c x
    accepted B M Q (groupCode W z Q g) u.val (encNat c) x.val =
      change (publicCache W z Q a.state) a.op (viewCode a.seen) := by
  simp only [accepted, findEvent_value W z Q g u le, hasEvent_value, foundId_value,
    Public.Group.deliver]
  cases e : g.index u c with
  | none => rfl
  | some i =>
    have hi := (event_limits e).1
    simp only [Option.isSome_some, Bool.true_and, Option.getD_some,
      canDeliver_value B W z Q g x le hi, dite_eq_left hi, receiveMsg_value W z Q g x hi le,
      inboxes_user]
    split <;> rfl

def ctr (req : Word) := left (right (right req))

@[fun_prop] theorem ctr_time {req : A → Word} (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ ctr (req a)) enc encBits :=
  left_time (right_time (right_time hr))

def deliverCache (M Q : Nat) (g req : Word) : Word :=
  if qTag req = 7 then left (accepted B M Q g (qWho req) (ctr req) (qOp req))
  else present g

def updateCache (M Q : Nat) (cache req y : Word) : Word :=
  if hasEvent cache then
    let g := right cache
    if qTag y = 3 then
      let entry := right (right y)
      present (publishMsg M Q g (qWho entry) (qSeen entry))
    else deliverCache B M Q g req
  else if qTag y = 2 then present (newGroup M Q (qWho y) (right (right y)))
  else absent

@[fun_prop] theorem deliverCache_time {m q : A → Nat} {g req : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ deliverCache B (m a) (q a) (g a) (req a)) enc encBits :=
  ((Inspect.qTag_time hr).decide_eq' (.const 7)).ite_decide
    (left_time (accepted_time B hm hq hg (Inspect.qWho_time hr) (ctr_time hr)
      (Inspect.qOp_time hr))) (present_time hg)

@[fun_prop] theorem updateCache_time {m q : A → Nat} {st req y : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) (hr : ComputableInPolyTime req enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ updateCache B (m a) (q a) (st a) (req a) (y a))
      enc encBits := by
  have h := right_time hs
  have tag := Inspect.qTag_time hy
  have e := right_time (right_time hy)
  have issue := publishMsg_time hm hq h (Inspect.qWho_time e) (Inspect.qSeen_time e)
  have init := newGroup_time hm hq (Inspect.qWho_time hy) e
  exact (hasEvent_time hs).ite
    ((tag.decide_eq' (.const 3)).ite_decide (present_time issue) (deliverCache_time B hm hq h hr))
    ((tag.decide_eq' (.const 2)).ite_decide (present_time init) (.const absent))

private def deliverAfter {V : Suite} (g : Public.Group (User M) V) :
    Request (User M) → Veil.Cache (User M) V
  | .deliver x c y => (g.deliver x c y).state
  | _ => some g

private theorem deliverCache_value (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))
    (le : g.rank ≤ Q+2) (req : Request (User M)) :
    deliverCache B M Q (groupCode W z Q g) (requestCode req) =
      publicCache W z Q (deliverAfter g req) := by
  cases req with
  | deliver u c x =>
    simp only [deliverCache, qTag, qWho, ctr, qOp, qSeen, requestCode, left_pair, right_pair,
      encUnary_apply, List.length_replicate, ite_true]
    rw [accepted_value B W z Q g le u c x, change, left_pair]
    rfl
  | _ =>
    simp only [deliverCache, qTag, requestCode, left_pair, encUnary_apply, List.length_replicate]
    rfl

theorem updateCache_value (S : Setup P bits) (W : Wire P) (z Q : Nat)
    (g : Veil.Cache (User M) (P z)) (lt : Public.boundary g < Q+2)
    (req : Request (User M)) (y : Response (User M) (P z) (bits z)) :
    updateCache B M Q (publicCache W z Q g) (requestCode req) (responseCode S W z y) =
      publicCache W z Q (Veil.record g req y) := by
  cases g with
  | none =>
    rcases y with (_|_|⟨u,p⟩|_|_|_) | (_|_)
    all_goals
      simp only [publicCache, maybeCode, updateCache, hasEvent, absent, left_pair,
        responseCode, replyCode, labelWord, qTag, qWho, unaryWord_length, right_pair,
        newGroup_value]
      rfl
  | some g =>
    change g.rank < Q+2 at lt
    have reach := deliverCache_value B W z Q g lt.le req
    rcases y with (_|_|_|⟨i,e⟩|_|_) | (_|_)
    all_goals
      simp only [publicCache, maybeCode, updateCache, hasEvent, present, left_pair, right_pair,
        responseCode, replyCode, labelWord, qTag, unaryWord_length, ite_true]
    all_goals try
      exact reach.trans (by cases req <;> rfl)
    simp only [qWho, qSeen, entryCode, entryWord, left_pair, right_pair,
      unaryWord_length, publishMsg_value W z Q g _ _ lt]
    rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
