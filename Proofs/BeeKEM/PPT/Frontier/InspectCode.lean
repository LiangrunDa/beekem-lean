module

public import Proofs.BeeKEM.PPT.Frontier.Protocol
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide

variable {M : Nat} {A : Type} {enc : A ↪ Word}

def viewCode (s : View) : Word := encList encUnary (s.sort (· ≤ ·))
def viewRead (v : Word) : List Nat := (Decoder.list Decoder.unary).decode v
def dagCode (Q : Nat) (g : DAG) : Word := tab (Q+2) fun i ↦ viewCode (g.past i)
def DagBound (Q : Nat) (g : DAG) : Prop := ∀ i, Q+2 ≤ i → g.past i = ∅

def requestCode : Request (User M) → Word
  | .create u xs => pair (encUnary 0) (pair (encUnary u.val)
      (pair (encList encUnary (xs.map Fin.val)) []))
  | .add u x => pair (encUnary 1) (pair (encUnary u.val) (pair (encUnary x.val) []))
  | .remove u x => pair (encUnary 2) (pair (encUnary u.val) (pair (encUnary x.val) []))
  | .update u => pair (encUnary 3) (pair (encUnary u.val) (pair [] []))
  | .challenge u c => pair (encUnary 4) (pair (encUnary u.val) (pair (encNat c) []))
  | .compromise u => pair (encUnary 5) (pair (encUnary u.val) (pair [] []))
  | .reveal u c => pair (encUnary 6) (pair (encUnary u.val) (pair (encNat c) []))
  | .deliver u c x => pair (encUnary 7) (pair (encUnary u.val) (pair (encNat c) (encUnary x.val)))

def queryCode : Query (User M) → Word
  | .create u i => pair (encUnary 0) (pair (encUnary u.val) (pair [] (encUnary i)))
  | .add u x i => pair (encUnary 1) (pair (encUnary u.val) (pair (encUnary x.val) (encUnary i)))
  | .remove u x i => pair (encUnary 2) (pair (encUnary u.val) (pair (encUnary x.val) (encUnary i)))
  | .update u i => pair (encUnary 3) (pair (encUnary u.val) (pair [] (encUnary i)))
  | .challenge u _ i => pair (encUnary 4) (pair (encUnary u.val) (pair [] (encUnary i)))
  | .compromise u s => pair (encUnary 5) (pair (encUnary u.val) (pair [] (viewCode s)))
  | .reveal u _ => pair (encUnary 6) (pair (encUnary u.val) (pair [] []))
  | .deliver u _ x => pair (encUnary 7) (pair (encUnary u.val) (pair (encUnary x.val) []))

def logCode (qs : List (Query (User M))) : Word := encList encBits (qs.map queryCode)

def reportCode (Q : Nat) (t : Transcript (User M)) : Word :=
  pair (dagCode Q t.dag) (pair (logCode t.log) [t.guess, t.autoWin])

def recordCode (req : Word) (op : Nat) (seen : Word) : Word :=
  let tag := (left req).length
  let args := right (right req)
  let target := if tag = 1 ∨ tag = 2 then left args else if tag = 7 then right args else []
  let value := if tag = 5 then seen else if 6 ≤ tag then [] else encUnary op
  pair (left req) (pair (left (right req)) (pair target value))

def snocLog (log entry : Word) : Word := log ++ encList encBits [entry]

theorem recordCode_value {S R : Type} (req : Request (User M)) (a : Answer S R) :
    recordCode (requestCode req) a.op (viewCode a.seen) = queryCode (req.record a) := by
  cases req <;> simp only [recordCode, requestCode, Request.record, queryCode,
    left_pair, right_pair, encUnary_apply, List.length_replicate] <;> rfl

theorem snocLog_value (qs : List (Query (User M))) (e : Query (User M)) :
    snocLog (logCode qs) (queryCode e) = logCode (qs ++ [e]) := by
  rw [snocLog, logCode, logCode, List.map_append, encList_append]
  rfl

theorem viewRead_value (v : View) : viewRead (viewCode v) = v.sort (· ≤ ·) :=
  (Decoder.list Decoder.unary).decode_enc _

theorem list_logCode (qs : List (Query (User M))) : list (logCode qs) = qs.map queryCode :=
  (Decoder.list Decoder.bits).decode_enc _

theorem get_dagCode_of_lt {Q i : Nat} (g : DAG) (hi : i < Q+2) :
    get (dagCode Q g) i = viewCode (g.past i) := by
  rw [dagCode, tab, get, list, (Decoder.list Decoder.bits).decode_enc,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem get_dagCode {Q : Nat} {g : DAG} (h : DagBound Q g) (i : Nat) :
    get (dagCode Q g) i = viewCode (g.past i) := by
  by_cases hi : i < Q+2
  · exact get_dagCode_of_lt g hi
  rw [h i (Nat.le_of_not_gt hi)]
  simp [get, dagCode, tab, list, Decoder.decode_enc,
    Nat.le_of_not_gt hi, viewCode]

@[fun_prop] theorem viewRead_time {v : A → Word} (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ viewRead (v x)) enc (encList encUnary) :=
  (Decoder.list Decoder.unary).computableInPolyTime.comp hv

@[fun_prop] theorem recordCode_time {req seen : A → Word} {op : A → Nat}
    (hr : ComputableInPolyTime req enc encBits) (ho : ComputableInPolyTime op enc encUnary)
    (hs : ComputableInPolyTime seen enc encBits) :
    ComputableInPolyTime (fun x ↦ recordCode (req x) (op x) (seen x)) enc encBits := by
  have tag := length_bits.comp (left_time hr)
  have args := right_time (right_time hr)
  have target := (decide_or (tag.decide_eq' (.const 1)) (tag.decide_eq' (.const 2))).ite_decide
    (left_time args) ((tag.decide_eq' (.const 7)).ite_decide (right_time args) (.const []))
  have num : ComputableInPolyTime (fun x ↦ encUnary (op x)) enc encBits :=
    ho.of_enc_eq fun _ ↦ rfl
  have value := (tag.decide_eq' (.const 5)).ite_decide hs
    ((unary_le' (.const 6) tag).ite_decide (.const []) num)
  exact pair_time (left_time hr) (pair_time (left_time (right_time hr)) (pair_time target value))

@[fun_prop] theorem snocLog_time {log entry : A → Word}
    (hl : ComputableInPolyTime log enc encBits) (he : ComputableInPolyTime entry enc encBits) :
    ComputableInPolyTime (fun x ↦ snocLog (log x) (entry x)) enc encBits :=
  bitsAppend hl (((cons encBits).comp (he.prod (.const []))).of_enc_eq fun _ ↦ rfl)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
