module

public import Proofs.BeeKEM.PPT.Frontier.RecordTags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Inspect

def actual (e : Word) : Bool := decide (1 ≤ qTag e ∧ qTag e ≤ 3 ∧ 0 < qOp e)

def firstOp (log : Word) : Nat := qOp (((list log).find? actual).getD blankEvent)

def owner (dg log : Word) : Nat := qWho (readEvent log (firstId dg (firstOp log)))

theorem firstOp_value (qs : List (Query (User M))) :
    firstOp (logCode qs) =
      (((Roster.events qs).find? (fun z ↦ decide (0 < z.1))).map Prod.fst).getD 0 := by
  rw [firstOp,list_logCode,Roster.events]
  induction qs with
  | nil =>
    simp [blankEvent, qOp, qSeen, right_pair]
  | cons e qs ih =>
    cases e <;>
      simp only [List.map_cons, List.find?_cons, List.filterMap_cons, Roster.item,
        actual, qTag, qOp, qSeen, queryCode, left_pair, right_pair, encUnary_apply,
        List.length_replicate] <;> try exact ih
    all_goals
      rename_i j
      by_cases ok : 0 < j
      · simp [ok,right_pair]
      · simpa [ok,qOp,qSeen,right_pair] using ih

theorem owner_value {g : DAG} (hg : DagBound Q g) (qs : List (Query (User M))) :
    owner (dagCode Q g) (logCode qs) = (HeaderLog.founder g qs).val := by
  rw [owner, firstOp_value, firstId_value hg, readEvent_value]
  dsimp only [HeaderLog.founder, Roster.creator]
  cases Roster.eventAt qs _ with
  | none => simp [eventWord, blankEvent, qWho,left_pair,right_pair]
  | some a =>
    cases a <;> simp [eventWord, qWho, queryCode, Roster.Event.author, encUnary_apply,left_pair,right_pair]

@[fun_prop] theorem firstOp_time {log : A → Word} (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ firstOp (log x)) enc encUnary := by
  have e := ComputableInPolyTime.snd encUnary encBits
  have test : ComputableInPolyTime (fun x : Nat × Word ↦ actual x.2)
      (encProd encUnary encBits) encBool :=
    decide_and (unary_le' (.const 1) (qTag_time e))
      (decide_and (unary_le' (qTag_time e) (.const 3)) (unary_lt' (.const 0) (qOp_time e)))
  have vals := (Decoder.list Decoder.bits).computableInPolyTime.comp hl
  exact qOp_time (optionGetDWithInput (findWith test (.const 0) vals) (.const blankEvent))

@[fun_prop] theorem owner_time {dg log : A → Word} (hd : ComputableInPolyTime dg enc encBits)
    (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ owner (dg x) (log x)) enc encUnary :=
  qWho_time (readEvent_time hl (firstId_time hd (firstOp_time hl)))

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
