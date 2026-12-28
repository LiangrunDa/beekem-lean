module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientRow

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def deliver (M Q : Nat) (g req : Word) (i : Nat) : Word :=
  if qTag req = 7 then
    if inView (seenIds g) i then receiveMsg M Q g (qOp req) i else g
  else g

def advance (M Q : Nat) (st req y : Word) : Word :=
  if qTag y = 2 then present (fresh M Q (qWho y))
  else if hasEvent st then
    let g := right st
    if qTag y = 3 then present (post M Q g (qWho (right (right y))))
    else if qTag y = 4 then present (deliver M Q g req (right y).length)
    else st
  else absent

def issued (st y : Word) : Nat :=
  if hasEvent st then if qTag y = 3 then eventId (right st) else 0 else 0

def atCounter (st : Word) (u : Nat) (c : Word) : Nat :=
  if hasEvent st then
    let g := right st
    foundId (eventAt (viewRead (get (authors g) u)) (initialCount g u) c)
  else 0

def note (st req y : Word) : Word :=
  let u := qWho req
  let op := if qTag req = 4 then atCounter st u (ctr req) else
    if qTag req = 0 then 0 else issued st y
  recordCode req op (inboxView st u)

section

variable {m q u i : A → Nat} {g st req y c : A → Word}

@[fun_prop] theorem deliver_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ deliver (m a) (q a) (g a) (req a) (i a)) enc encBits :=
  ((Inspect.qTag_time hr).decide_eq' (.const 7)).ite_decide
    ((inView_time (seenIds_time hg) hi).ite (receiveMsg_time hm hq hg (Inspect.qOp_time hr) hi)
      hg) hg

@[fun_prop] theorem advance_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ advance (m a) (q a) (st a) (req a) (y a)) enc encBits := by
  have tag := Inspect.qTag_time hy
  have g := right_time hs
  have first := fresh_time hm hq (Inspect.qWho_time hy)
  have publish := post_time hm hq g (Inspect.qWho_time (right_time (right_time hy)))
  have update := deliver_time hm hq g hr (length_bits.comp (right_time hy))
  exact (tag.decide_eq' (.const 2)).ite_decide (present_time first)
    ((hasEvent_time hs).ite ((tag.decide_eq' (.const 3)).ite_decide (present_time publish)
      ((tag.decide_eq' (.const 4)).ite_decide (present_time update) hs)) (.const absent))

@[fun_prop] theorem issued_time (hs : ComputableInPolyTime st enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ issued (st a) (y a)) enc encUnary :=
  (hasEvent_time hs).ite (((Inspect.qTag_time hy).decide_eq' (.const 3)).ite_decide
    (eventId_time (right_time hs)) (.const 0)) (.const 0)

@[fun_prop] theorem atCounter_time (hs : ComputableInPolyTime st enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun a ↦ atCounter (st a) (u a) (c a)) enc encUnary := by
  have g := right_time hs
  have ids := viewRead_time (get_time (authors_time g) hu)
  have hit := foundId_time (eventAt_time ids (initialCount_time g hu) hc)
  exact (hasEvent_time hs).ite hit (.const 0)

@[fun_prop] theorem note_time (hs : ComputableInPolyTime st enc encBits)
    (hr : ComputableInPolyTime req enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ note (st a) (req a) (y a)) enc encBits := by
  have tag := Inspect.qTag_time hr
  have u := Inspect.qWho_time hr
  have op := (tag.decide_eq' (.const 4)).ite_decide (atCounter_time hs u (ClientView.ctr_time hr))
    ((tag.decide_eq' (.const 0)).ite_decide (.const 0) (issued_time hs hy))
  exact recordCode_time hr op (inboxView_time hs u)

end

variable {V : Suite} (Q : Nat)

private def received (g : Public.Group (User M) V) (i : Nat) :
    Request (User M) → Public.Group (User M) V
  | .deliver _ _ x => Phase.delivered g x i
  | _ => g

private theorem deliver_value (g : Public.Group (User M) V) (le : g.rank ≤ Q+2)
    (req : Request (User M)) (i : Nat) :
    deliver M Q (encodeRow Q g) (requestCode req) i = encodeRow Q (received g i req) := by
  cases req with
  | deliver _ _ x =>
    simp only [deliver, requestCode, qTag, qOp, qSeen, left_pair, right_pair, size_unary,
      ite_true, seen_row, inView_value, decide_eq_true_eq, received, Phase.delivered]
    by_cases h : i ∈ g.seen
    · rw [ite_eq_left h, dite_eq_left h, receive_value Q g x h le]
    rw [ite_eq_right h, dite_eq_right h]
  | _ =>
    simp only [deliver, requestCode, qTag, left_pair, size_unary]
    rfl

variable (S : Setup P bits) (W : Wire P) (z : Nat) (g : Phase.Seen (User M) (P z))

theorem advance_value (lt : Public.boundary g < Q+2) (req : Request (User M))
    (y : Phase.Answer (User M) (P z) (bits z)) :
    advance M Q (cache Q (Phase.Meter.store g)) (requestCode req) (responseCode S W z y) =
      cache Q (Phase.Meter.store (Phase.advance g req y)) := by
  rw [cache_store, cache_store]
  cases g with
  | none =>
    rcases y with (_|_|⟨u,p⟩|_|_|_) | (_|_)
    all_goals
      simp only [advance, maybeCode, hasEvent, absent, left_pair, right_pair,
        responseCode, replyCode, labelWord, qTag, qWho, unaryWord_length]
    · rfl
    · rfl
    · exact congrArg present (fresh_value Q u p)
    · rfl
    · cases req <;> rfl
    all_goals rfl
  | some g =>
    change g.rank < Q+2 at lt
    rcases y with (_|_|⟨u,p⟩|⟨c,e⟩|⟨i⟩|_) | (_|_)
    all_goals
      simp only [advance, maybeCode, hasEvent, present, left_pair, right_pair,
        responseCode, replyCode, labelWord, qTag, qWho, unaryWord_length, decide_eq_true_eq, ↓reduceIte]
    · rfl
    · rfl
    · exact congrArg present (fresh_value Q u p)
    · simp only [entryCode, entryWord, left_pair, right_pair, unaryWord_length]
      exact congrArg present (post_value Q g e.author e.msg lt)
    · have eq := congrArg present (deliver_value Q g lt.le req i)
      exact eq.trans (by cases req <;> rfl)
    all_goals rfl

theorem issued_value (y : Phase.Answer (User M) (P z) (bits z)) :
    issued (cache Q (Phase.Meter.store g)) (responseCode S W z y) = Phase.issue g y := by
  rw [cache_store]
  cases g <;> rcases y with (_|_|_|_|_|_) | (_|_)
  all_goals
    simp only [issued, maybeCode, hasEvent, present, absent, left_pair, right_pair, responseCode,
      replyCode, labelWord, qTag, unaryWord_length, id_row]
    rfl

theorem atCounter_value (u : User M) (c : Nat) :
    atCounter (cache Q (Phase.Meter.store g)) u.val (encNat c) =
      (g.bind fun t ↦ t.index u c).getD 0 := by
  rw [cache_store]
  cases g with
  | none => simp only [atCounter, hasEvent_code]; rfl
  | some g =>
    simp only [atCounter, hasEvent, maybeCode, present, left_pair, right_pair,
      sent_row, get_arr, viewRead, Decoder.decode_enc, initialCount, founder_row, Fin.val_inj,
      decide_eq_true_eq, ite_true]
    rw [eventAt_value, foundId_value]
    rfl

theorem inbox_value (u : User M) :
    inboxView (cache Q (Phase.Meter.store g)) u.val =
      viewCode (g.elim ∅ fun t ↦ t.inbox u) := by
  rw [cache_store]
  cases g with
  | none => simp only [inboxView, hasEvent_code]; rfl
  | some g =>
    simp only [inboxView, hasEvent, maybeCode, present, left_pair, right_pair,
      inbox_row, inboxCode, get_arr, Option.elim_some, decide_eq_true_eq, ite_true]

theorem note_value (req : Request (User M)) (y : Phase.Answer (User M) (P z) (bits z)) :
    note (cache Q (Phase.Meter.store g)) (requestCode req) (responseCode S W z y) =
      queryCode (Phase.record g req y) := by
  cases req <;>
    simp only [note, recordCode, requestCode, qTag, qWho, ctr, left_pair, right_pair, size_unary,
      issued_value Q S W z g, atCounter_value Q z g, inbox_value Q z g,
      Phase.record, queryCode] <;> rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
