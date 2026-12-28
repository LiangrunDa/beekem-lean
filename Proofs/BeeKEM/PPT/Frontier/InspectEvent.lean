module

public import Proofs.BeeKEM.PPT.Frontier.InspectLog
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

def blankEvent : Word := pair [] (pair [] (pair [] []))

def eventWord (i : Nat) : Option (Roster.Event (User M)) → Word
  | none => blankEvent
  | some (.add a b) => queryCode (.add a b i)
  | some (.remove a b) => queryCode (.remove a b i)
  | some (.update a) => queryCode (.update a i)

def fromOp (i : Nat) (e : Word) : Bool := decide (1 ≤ qTag e ∧ qTag e ≤ 3 ∧ qOp e = i)

def readEvent (log : Word) (i : Nat) : Word :=
  ((list log).find? (fromOp i)).getD blankEvent

theorem readEvent_value (qs : List (Query (User M))) (i : Nat) :
    readEvent (logCode qs) i = eventWord i (Roster.eventAt qs i) := by
  rw [readEvent, list_logCode, Roster.eventAt, Roster.events]
  induction qs with
  | nil => rfl
  | cons e qs ih =>
    cases e <;>
      simp only [List.map_cons, List.find?_cons, List.filterMap_cons, Roster.item,
        fromOp, qTag, qOp, qSeen, queryCode, left_pair, right_pair, encUnary_apply,
        List.length_replicate] <;> try exact ih
    all_goals
      rename_i j
      by_cases h : j = i
      · subst j
        simp only [decide_true]
        rfl
      · simpa [h] using ih

def firstId (dg : Word) (c : Nat) : Nat := (viewRead (get dg c) ++ [c]).getD 0 0

theorem sort_atEvent (g : DAG) (i : Nat) : (g.atEvent i).sort = (g.past i).sort ++ [i] := by
  rw [← prior_append_batch g (g.atEvent i), g.prior_event, g.batch_event, Finset.sort_singleton]

theorem firstId_value (h : DagBound Q g) (c : Nat) :
    firstId (dagCode Q g) c = Roster.first g c := by
  have hi : 0 < (g.atEvent c).sort.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr (Finset.insert_nonempty ..)
  rw [firstId, get_dagCode h, viewRead_value, ← sort_atEvent,
    List.getD_eq_getElem _ _ hi, Finset.sorted_zero_eq_min']
  rfl

def stampCode : Option Nat → Nat
  | none => 0
  | some i => i+1

def startStamp (dg log : Word) (c x : Nat) : Nat :=
  let e := readEvent log (firstId dg c)
  if 0 < qTag e ∧ qWho e = x then 1 else 0

theorem startStamp_value (h : DagBound Q g) (qs : List (Query (User M))) (c : Nat) (x : User M) :
    startStamp (dagCode Q g) (logCode qs) c x.val = stampCode (Roster.start g qs c x) := by
  let e := readEvent (logCode qs) (firstId (dagCode Q g) c)
  have ok : (0 < qTag e ∧ qWho e = x.val) ↔ Roster.creator g qs c = some x := by
    unfold e
    rw [firstId_value h, readEvent_value, Roster.creator]
    cases Roster.eventAt qs (Roster.first g c) with
    | none => simp [qTag, eventWord, blankEvent, left_pair]
    | some ev =>
      cases ev <;> simp [qTag, qWho, eventWord, queryCode, left_pair, right_pair,
        Roster.Event.author, Fin.val_inj]
  unfold startStamp Roster.start
  by_cases hit : Roster.creator g qs c = some x
  · rw [ite_eq_left (ok.mpr hit), ite_eq_left hit]; rfl
  · rw [ite_eq_right (mt ok.mp hit), ite_eq_right hit]; rfl

def pushes (e : Word) (x prev i : Nat) : Nat :=
  if qTag e = 1 ∧ x = qTarget e ∧ prev = 0 then i+2
  else if qTag e = 2 ∧ x = qTarget e then 0
  else if qTag e = 3 ∧ x = qWho e ∧ prev ≠ 0 then i+2
  else prev

def stampPush (log : Word) (x prev i : Nat) : Nat :=
  pushes (readEvent log i) x prev i

theorem stampPush_value (qs : List (Query (User M))) (x : User M) (z : Roster.Tags (User M))
    (i : Nat) :
    stampPush (logCode qs) x.val (stampCode (z x)) i = stampCode (Roster.push qs z i x) := by
  simp only [stampPush, readEvent_value, Roster.push]
  cases Roster.eventAt qs i with
  | none => rfl
  | some ev =>
    cases ev <;> rename_i b <;> by_cases h : x = b
    all_goals
      first
      | subst b
        cases hz : z x <;> simp [pushes, stampCode, qTag, qWho, qTarget, queryCode, eventWord,
          left_pair, right_pair]
        all_goals simp [hz]
      | simp [pushes, qTag, qWho, qTarget, queryCode, eventWord,
          left_pair, right_pair, Fin.val_inj, h]

def stampDeleted (log : Word) (x : Nat) (ids : List Nat) : Bool :=
  ids.any fun i ↦
    let e := readEvent log i
    decide (qTag e = 2 ∧ x = qTarget e)

theorem stampDeleted_value (qs : List (Query (User M))) (x : User M) (ids : List Nat) :
    stampDeleted (logCode qs) x.val ids = Roster.deleted qs ids x := by
  unfold stampDeleted Roster.deleted
  apply congrArg (List.any ids)
  funext i
  rw [readEvent_value]
  cases Roster.eventAt qs i with
  | none => rfl
  | some e =>
    cases e <;> simp [qTag, qTarget, eventWord, queryCode, left_pair, right_pair, Fin.val_inj]

section Time

variable {log dg e : A → Word} {i c x prev : A → Nat} {ids : A → List Nat}

@[fun_prop] theorem fromOp_time (hi : ComputableInPolyTime i enc encUnary)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a ↦ fromOp (i a) (e a)) enc encBool :=
  decide_and (unary_le' (.const 1) (qTag_time he))
    (decide_and (unary_le' (qTag_time he) (.const 3)) ((qOp_time he).decide_eq' hi))

@[fun_prop] theorem readEvent_time (hl : ComputableInPolyTime log enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ readEvent (log a) (i a)) enc encBits := by
  have idx := ComputableInPolyTime.fst encUnary encBits
  have entry := ComputableInPolyTime.snd encUnary encBits
  have vals := (Decoder.list Decoder.bits).computableInPolyTime.comp hl
  exact optionGetDWithInput (findWith (fromOp_time idx entry) hi vals) (.const blankEvent)

@[fun_prop] theorem firstId_time (hd : ComputableInPolyTime dg enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a ↦ firstId (dg a) (c a)) enc encUnary := by
  have ids := viewRead_time (get_time hd hc)
  have full := (listAppend encUnary).comp (ids.prod ((cons encUnary).comp (hc.prod (.const []))))
  exact listGetDWithInput full (.const 0) 0

@[fun_prop] theorem startStamp_time (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) (hc : ComputableInPolyTime c enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ startStamp (dg a) (log a) (c a) (x a)) enc encUnary := by
  have event := readEvent_time hl (firstId_time hd hc)
  exact (decide_and (unary_lt' (.const 0) (qTag_time event))
    ((qWho_time event).decide_eq' hx)).ite_decide (.const 1) (.const 0)

@[fun_prop] theorem stampPush_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) (hp : ComputableInPolyTime prev enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ stampPush (log a) (x a) (prev a) (i a)) enc encUnary := by
  have event := readEvent_time hl hi
  have tag := qTag_time event
  have target := hx.decide_eq' (qTarget_time event)
  have who := hx.decide_eq' (qWho_time event)
  have fresh := unary_add' hi (.const 2)
  have add := decide_and (tag.decide_eq' (.const 1)) (decide_and target (hp.decide_eq' (.const 0)))
  have del := decide_and (tag.decide_eq' (.const 2)) target
  have rotate := decide_and (tag.decide_eq' (.const 3)) (decide_and who (hp.decide_ne (.const 0)))
  exact add.ite_decide fresh (del.ite_decide (.const 0) (rotate.ite_decide fresh hp))

@[fun_prop] theorem stampDeleted_time (hl : ComputableInPolyTime log enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ stampDeleted (log a) (x a) (ids a)) enc encBool := by
  have base := ComputableInPolyTime.fst enc encUnary
  have event := readEvent_time (hl.comp base) (ComputableInPolyTime.snd enc encUnary)
  exact anyWith (decide_and ((qTag_time event).decide_eq' (.const 2))
    ((hx.comp base).decide_eq' (qTarget_time event))) id' hi

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
