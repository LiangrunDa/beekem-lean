module

public import Proofs.BeeKEM.PPT.Frontier.ClientLedger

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

open Pack.Syntax (UnitSuite)

def unitWire : Wire (fun _ ↦ UnitSuite) where
  pk _ := ⟨fun _ ↦ [], fun _ _ _ ↦ Subsingleton.elim _ _⟩
  ct _ := ⟨fun _ ↦ [], fun _ _ _ ↦ Subsingleton.elim _ _⟩

def encoded (Q : Nat) (a : Pack.Syntax.Answer (User M)) :=
  change (publicCache unitWire 0 Q a.state) a.op (viewCode a.seen)

def issue (M Q : Nat) (g : Word) (u : Nat) (msg : Word) : Word :=
  let next := publishMsg M Q g u msg
  change (present next) (eventId g) (seenIds next)

def initSyntax (M Q : Nat) (req : Word) : Word :=
  if qTag req = 0 ∧ ctr req = [] then
    change (present (newGroup M Q (qWho req) [])) 0 (viewCode ∅)
  else change absent 0 (viewCode ∅)

variable (B : Builder)

def postSyntax (M Q : Nat) (g req : Word) : Word :=
  let u := qWho req
  let x := qTarget req
  let tag := qTag req
  let t := userTree B g u
  let denied := change (present g) 0 (viewCode ∅)
  if tag = 1 then
    if treeMember u t && !treeMember x t then issue M Q g u (addMsg x []) else denied
  else if tag = 2 then
    if treeMember u t && treeMember x t && decide (u ≠ x) then
      issue M Q g u (removeMsg x []) else denied
  else if tag = 3 then
    if treeMember u t then issue M Q g u (updateMsg u (pair [] []) []) else denied
  else denied

def runSyntax (M Q : Nat) (st req : Word) : Word :=
  let u := qWho req
  let tag := qTag req
  if hasEvent st then
    let g := right st
    if tag = 5 then change st 0 (get (inboxes g) u)
    else if tag = 7 then accepted B M Q g u (ctr req) (qOp req)
    else if tag = 4 ∨ tag = 6 then
      change st (foundId (findEvent g u (ctr req))) (seenIds g)
    else postSyntax B M Q g req
  else initSyntax M Q req

section

variable {m q u : A → Nat} {st g req msg : A → Word}

@[fun_prop] theorem issue_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hs : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a ↦ issue (m a) (q a) (g a) (u a) (msg a)) enc encBits := by
  have next := publishMsg_time hm hq hg hu hs
  exact change_time (present_time next) (eventId_time hg) (seenIds_time next)

@[fun_prop] theorem initSyntax_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ initSyntax (m a) (q a) (req a)) enc encBits := by
  have ok := decide_and ((Inspect.qTag_time hr).decide_eq' (.const 0))
    ((ctr_time hr).decide_eq' (.const []))
  exact ok.ite_decide
    (change_time (present_time (newGroup_time hm hq (Inspect.qWho_time hr) (.const [])))
      (.const 0) (.const (viewCode ∅))) (.const (change absent 0 (viewCode ∅)))

@[fun_prop] theorem postSyntax_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hg : ComputableInPolyTime g enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ postSyntax B (m a) (q a) (g a) (req a)) enc encBits := by
  have u := Inspect.qWho_time hr
  have x := Inspect.qTarget_time hr
  have tag := Inspect.qTag_time hr
  have t := userTree_time B hg u
  have auth := treeMember_time u t
  have live := treeMember_time x t
  have add := bool_and' auth (bool_not.comp live)
  have rm := bool_and' (bool_and' auth live) (u.decide_ne x)
  have fail := change_time (present_time hg) (.const 0) (.const (viewCode ∅))
  have a := issue_time hm hq hg u (addMsg_time x (.const []))
  have b := issue_time hm hq hg u (removeMsg_time x (.const []))
  have c := issue_time hm hq hg u (updateMsg_time u (.const (pair [] [])) (.const []))
  exact (tag.decide_eq' (.const 1)).ite_decide (add.ite a fail)
    ((tag.decide_eq' (.const 2)).ite_decide (rm.ite b fail)
      ((tag.decide_eq' (.const 3)).ite_decide (auth.ite c fail) fail))

@[fun_prop] theorem runSyntax_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ runSyntax B (m a) (q a) (st a) (req a)) enc encBits := by
  have u := Inspect.qWho_time hr
  have tag := Inspect.qTag_time hr
  have g := right_time hs
  have op := foundId_time (findEvent_time g u (ctr_time hr))
  have comp := change_time hs (.const 0) (get_time (inboxes_time g) u)
  have del := accepted_time B hm hq g u (ctr_time hr) (Inspect.qOp_time hr)
  have chk := decide_or (tag.decide_eq' (.const 4)) (tag.decide_eq' (.const 6))
  exact (hasEvent_time hs).ite
    ((tag.decide_eq' (.const 5)).ite_decide comp
      ((tag.decide_eq' (.const 7)).ite_decide del
        (chk.ite_decide (change_time hs op (seenIds_time g)) (postSyntax_time B hm hq g hr))))
    (initSyntax_time hm hq hr)

end

variable (Q : Nat) (g : Public.Group (User M) UnitSuite)

theorem issue_value (lt : g.rank < Q+2) (u : User M) (msg : Message (User M) UnitSuite) :
    issue M Q (groupCode unitWire 0 Q g) u.val (msgCode unitWire 0 msg) =
      encoded Q (Pack.Syntax.result (g.issue u msg)) := by
  simp only [issue, publishMsg_value unitWire 0 Q g u msg lt, eventId_value, seenIds_value]
  rfl

private theorem nonempty (x : User M) (xs : List (User M)) :
    encList encUnary ((x :: xs).map Fin.val) ≠ [] := by
  intro h
  have k := congrArg List.length h
  simp only [List.map_cons, Cslib.Encoding.length_encList, List.sum_cons,
    List.length_cons, List.length_nil] at k
  omega

theorem initSyntax_value (req : Request (User M)) :
    initSyntax M Q (requestCode req) = encoded Q (Pack.Syntax.step none req) := by
  cases req with
  | create u xs =>
    simp only [initSyntax, qTag, requestCode, left_pair, encUnary_apply, List.length_replicate,
      true_and, ctr, qWho, right_pair]
    cases xs with
    | nil =>
      rw [ite_eq_left (by rfl), show newGroup M Q u.val [] =
        groupCode unitWire 0 Q (Public.Group.create u ()) from newGroup_value unitWire 0 Q u ()]
      rfl
    | cons x xs =>
      rw [ite_eq_right (nonempty x xs)]
      rfl
  | _ =>
    simp only [initSyntax, qTag, requestCode, left_pair, encUnary_apply, List.length_replicate]
    rfl

theorem runSyntax_value (st : Pack.Syntax.State (User M)) (lt : Public.boundary st < Q+2)
    (req : Request (User M)) :
    runSyntax B M Q (publicCache unitWire 0 Q st) (requestCode req) =
      encoded Q (Pack.Syntax.step st req) := by
  cases st with
  | none =>
    simp only [runSyntax, publicCache, maybeCode, absent, hasEvent, left_pair]
    exact initSyntax_value Q req
  | some g =>
    change g.rank < Q+2 at lt
    have eq := issue_value Q g lt
    cases req <;> simp [runSyntax, publicCache, maybeCode, hasEvent, present, left_pair,
      right_pair, qTag, qWho, qTarget, qOp, qSeen, ctr, requestCode, encUnary_apply,
      postSyntax, userTree_value B unitWire 0 Q g lt.le, treeMember_value,
      ne_eq, Fin.val_inj, Pack.Syntax.step, Pack.Syntax.ordinary]
    case add u x =>
      split
      · exact eq u (.add x ())
      rfl
    case remove u x =>
      split
      · exact eq u (.remove x [])
      rfl
    case update u =>
      split
      · exact eq u (.update u ⟨(),[]⟩ [])
      rfl
    case deliver u c x => exact accepted_value B unitWire 0 Q g lt.le u c x
    case compromise u =>
      rw [inboxes_user]
      rfl
    case create u xs => cases xs <;> rfl
    all_goals
      rename_i u c
      erw [findEvent_value unitWire 0 Q g u lt.le c, foundId_value, seenIds_value]
      rfl

def shadow (Q : Nat) (v : Observe.State (User M)) : Word :=
  pair (publicCache unitWire 0 Q v.s) (logCode v.log)

def shadowStep (M Q : Nat) (state req : Word) : Word :=
  let a := runSyntax B M Q (left state) req
  pair (left a) (snocLog (right state) (recordCode req (qWho a) (right (right a))))

@[fun_prop] theorem shadowStep_time {m q : A → Nat} {state req : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime state enc encBits) (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ shadowStep B (m a) (q a) (state a) (req a))
      enc encBits := by
  have out := runSyntax_time B hm hq (left_time hs) hr
  exact pair_time (left_time out) (snocLog_time (right_time hs)
    (recordCode_time hr (Inspect.qWho_time out) (right_time (right_time out))))

theorem shadowStep_value (v : Observe.State (User M)) (lt : Public.boundary v.s < Q+2)
    (req : Request (User M)) :
    shadowStep B M Q (shadow Q v) (requestCode req) =
      shadow Q (Observe.step v req).value := by
  simp only [shadowStep, shadow, left_pair, right_pair, runSyntax_value B Q v.s lt, encoded,
    change, qWho, unaryWord_length, recordCode_value, snocLog_value, Observe.step_log]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
