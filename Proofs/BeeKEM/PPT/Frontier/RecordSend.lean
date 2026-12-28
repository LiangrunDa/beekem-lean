module

public import Proofs.BeeKEM.PPT.Frontier.RecordSendPath

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels TreeStack

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Inspect

def send (M Q h op : Nat) (log tree : Word) : Word :=
  let event := readEvent log op
  let target := qTarget event
  let u := qWho event
  if qTag event = 1 then addMsg target (unaryWord target)
  else if qTag event = 3 then
    updateMsg u (writePath M Q h (rowSlot Q op) u tree) (treeDirect u tree)
  else removeMsg target (treeDirect target tree)

theorem send_eq (M Q h op : Nat) (qs : List (Query (User M)))
    (t : Tree (User M) (Scheme M Q h)) :
    send M Q h op (logCode qs) (treeCode (wire M Q h) 0 t) =
      msgCode (wire M Q h) 0
        ((HeaderLog.action (symbol (Q := Q) (h := h)) qs op).send (Header.keys _) t) := by
  rw [send, readEvent_value, HeaderLog.action]
  cases Roster.eventAt qs op with
  | none =>
    change removeMsg (0 : User M).val (treeDirect (0 : User M).val _) = _
    rw [treeDirect_value (wire M Q h) 0 (0 : User M) t]
    rfl
  | some event =>
    cases event with
    | add u x =>
      simp only [eventWord, queryCode, qTag, qTarget, left_pair, right_pair, size_unary,
        ite_true, Action.send, msgCode]
      rw [symbol_value, init_id]
    | remove u x =>
      simp only [eventWord, queryCode, qTag, qTarget, left_pair, right_pair, size_unary,
        OfNat.ofNat_ne_one, ite_false, Action.send, msgCode]
      rw [treeDirect_value (wire M Q h) 0 x t]
      rfl
    | update u =>
      simp only [eventWord, queryCode, qTag, qWho, left_pair, right_pair, size_unary,
        OfNat.ofNat_ne_one, ite_false, ite_true, Action.send, msgCode, rowSlot_value]
      rw [writePath_value (Repeated.slot Q op) u t, treeDirect_value (wire M Q h) 0 u t]
      rfl

theorem send_value (M Q h op : Nat) (qs : List (Query (User M)))
    (t : Tree (User M) (Scheme M Q h)) (_pos : 0 < h) (_depth : t.depth < h)
    (_start : 0 < op) (_last : op ≤ Q+1) :
    send M Q h op (logCode qs) (treeCode (wire M Q h) 0 t) =
      msgCode (wire M Q h) 0
        ((HeaderLog.action (symbol (Q := Q) (h := h)) qs op).send (Header.keys _) t) :=
  send_eq M Q h op qs t

@[fun_prop] theorem send_time {M Q h op : A → Nat} {log tree : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (ht : ComputableInPolyTime tree enc encBits) :
    ComputableInPolyTime
      (fun x ↦ send (M x) (Q x) (h x) (op x) (log x) (tree x)) enc encBits := by
  have event := readEvent_time hl ho
  have tag := qTag_time event
  have target := qTarget_time event
  have u := qWho_time event
  have path := writePath_time hm hq hh (rowSlot_time hq ho) u ht
  exact (tag.decide_eq' (.const 1)).ite_decide (addMsg_time target (unaryWord_time target))
    ((tag.decide_eq' (.const 3)).ite_decide (updateMsg_time u path (treeDirect_time u ht))
      (removeMsg_time target (treeDirect_time target ht)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
