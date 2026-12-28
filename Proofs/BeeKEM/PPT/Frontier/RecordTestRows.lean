module

public import Proofs.BeeKEM.PPT.Frontier.RecordTags
public import Proofs.BeeKEM.PPT.Frontier.LayerViewMark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def receivers (v : Word) : List Word := (list (right (right v))).map left

def layersOf (msg : Word) : List (List Word) :=
  if (left msg).length = 2 then
    let patch := left (right (right msg))
    (list (right patch)).reverse.map receivers
  else []

def readRows (log msgs : Word) (i : Nat) : List (List Word) :=
  if Inspect.isUpdate log (i+1) then layersOf (get msgs (i+1)) else []

theorem layersOf_value {P : Nat → Suite} (W : Wire P) (z : Nat)
    (msg : Message (User M) (P z)) :
    layersOf (msgCode W z msg) = (HeaderLog.rows msg).map (List.map (W.pk z)) := by
  have read (xs : List Word) : list (encList encBits xs) = xs :=
    (Decoder.list Decoder.bits).decode_enc _
  cases msg <;>
    simp [layersOf, msgCode, addMsg, removeMsg, updateMsg, left_pair, right_pair,
      encUnary_apply, HeaderLog.rows, Message.versions, patchCode, read, List.map_reverse,
      Function.comp_def, receivers, versionCode]

def observed (Q h : Nat) (t : Transcript (User M)) (i : Wide.Slot Q) :
    List (List (Tags M Q h)) :=
  if Evidence.issued t i then HeaderLog.peerRows symbol t.dag t.log (i.val+1) else []

theorem readRows_value (t : Transcript (User M)) (i : Wide.Slot Q) :
    readRows (logCode t.log) (messages M Q h t.dag t.log (Q+1)) i.val =
      (observed Q h t i).map (List.map ((wire M Q h).pk 0)) := by
  have op : i.val+1 < Q+2 := Nat.succ_lt_succ i.isLt
  have eq : Inspect.isUpdate (logCode t.log) (i.val+1) = Evidence.issued t i :=
    Bool.eq_iff_iff.mpr ((Inspect.isUpdate_iff t.log _).trans Evidence.issued_iff.symm)
  rw [readRows, eq, observed]
  split
  · rw [messages, get_msgArray _ _ _ _ op, layersOf_value]
    rfl
  · rfl

theorem inputs_observed (k : Nat) (t : Transcript (User M)) (i : Wide.Slot Q) :
    (Evidence.byLog Q h k t).inputs i =
      (observed Q h t i).map (List.map (Evidence.group symbol)) := by
  unfold observed
  simp only [Evidence.byLog, Evidence.observe, Evidence.view]
  split <;> rfl

theorem receivers_time : ComputableInPolyTime receivers encBits (encList encBits) := by
  have w := ComputableInPolyTime.id' (encIn := encBits)
  have boxes := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time (right_time w))
  exact (ComputableInPolyTime.map (left_time w)).comp boxes

theorem layersOf_time :
    ComputableInPolyTime layersOf encBits (encList (encList encBits)) := by
  have w := ComputableInPolyTime.id' (encIn := encBits)
  have tag := length_bits.comp (left_time w)
  have patch := left_time (right_time (right_time w))
  have vs := (Decoder.list Decoder.bits).computableInPolyTime.comp (right_time patch)
  have labels := (ComputableInPolyTime.map receivers_time).comp ((listReverse encBits).comp vs)
  exact (tag.decide_eq' (.const 2)).ite_decide labels (.const [])

@[fun_prop] theorem readRows_time {log msgs : A → Word} {i : A → Nat}
    (hl : ComputableInPolyTime log enc encBits) (hm : ComputableInPolyTime msgs enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ readRows (log x) (msgs x) (i x)) enc
      (encList (encList encBits)) := by
  have op := unary_add' hi (.const 1)
  exact (Inspect.isUpdate_time hl op).ite_decide (layersOf_time.comp (get_time hm op)) (.const [])

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
