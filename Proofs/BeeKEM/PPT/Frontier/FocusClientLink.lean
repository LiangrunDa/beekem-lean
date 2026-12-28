module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientSize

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

def route (cfg : Word) (j : Nat) (req : Word) : Word :=
  if qTag req = 4 then
    if qWho cfg ≤ j ∧ j < qTarget cfg then req else pair (unaryWord 6) (right req)
  else req

def respond (cfg : Word) (j : Nat) (req y : Word) : Word :=
  if qTag req = 4 then
    if qTag y = 7 then
      if j < qWho cfg then labelWord 7 (get (qSeen cfg) j) else y
    else y
  else y

def charge (req : Word) : Nat := if qTag req = 4 then 1 else 0

section

variable {j : A → Nat} {cfg req y : A → Word}

@[fun_prop] theorem route_time (hc : ComputableInPolyTime cfg enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ route (cfg a) (j a) (req a)) enc encBits := by
  have lo := unary_le' (Inspect.qWho_time hc) hj
  have hi := unary_lt' hj (Inspect.qTarget_time hc)
  exact ((Inspect.qTag_time hr).decide_eq' (.const 4)).ite_decide
    ((decide_and lo hi).ite_decide hr (pair_time (.const (unaryWord 6)) (right_time hr))) hr

@[fun_prop] theorem respond_time (hc : ComputableInPolyTime cfg enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) (hr : ComputableInPolyTime req enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ respond (cfg a) (j a) (req a) (y a)) enc encBits := by
  have tag := (Inspect.qTag_time hr).decide_eq' (.const 4)
  have got := (Inspect.qTag_time hy).decide_eq' (.const 7)
  have pre := unary_lt' hj (Inspect.qWho_time hc)
  have rnd := labelWord_time (.const 7) (get_time (Inspect.qSeen_time hc) hj)
  exact tag.ite_decide (got.ite_decide (pre.ite_decide rnd hy) hy) hy

@[fun_prop] theorem charge_time (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ charge (req a)) enc encUnary :=
  ((Inspect.qTag_time hr).decide_eq' (.const 4)).ite_decide (.const 1) (.const 0)

end

theorem charge_value (req : Request (User M)) :
    charge (requestCode req) = req.cost := by
  cases req <;> simp only [charge, qTag, requestCode, left_pair, size_unary] <;> rfl

theorem route_value (k j : Nat) (seg : Phase.Meter.Segment (Q+1))
    (p : Fin (Q+1) → Bits n) (req : Request (User M)) :
    route (control M Q k seg p) j (requestCode req) =
      requestCode (Phase.send seg.lo seg.hi j req) := by
  cases req with
  | challenge u c =>
    simp only [route, control, qTag, qWho, qTarget, requestCode, left_pair, right_pair,
      unaryWord_length, size_unary, ite_true, Phase.send]
    split <;> rfl
  | _ => simp only [route, requestCode, qTag, left_pair, size_unary]; rfl

variable (S : Setup P bits) (W : Wire P) (z : Nat)

theorem respond_value (k j : Nat) (seg : Phase.Meter.Segment (Q+1))
    (p : Fin (Q+1) → Bits (bits z)) (req : Request (User M))
    (y : Phase.Answer (User M) (P z) (bits z)) :
    respond (control M Q k seg p) j (requestCode req) (responseCode S W z y) =
      responseCode S W z (Phase.respond (seg.front p) j req y) := by
  cases req with
  | challenge u c =>
    rcases y with (_|_|_|_|_|_) | (_|v)
    all_goals
      simp only [respond, qTag, requestCode, responseCode, replyCode,
        labelWord, left_pair, size_unary, unaryWord_length, ite_true]
    all_goals try rfl
    simp only [control, qWho, qSeen, left_pair, right_pair, unaryWord_length, Phase.respond]
    by_cases h : j < seg.lo
    · have valid := h.trans_le (seg.ordered.trans seg.limit)
      rw [ite_eq_left h, dite_eq_left h, get_arr_of_lt _ valid]
      rfl
    rw [ite_eq_right h, dite_eq_right h]
  | _ => simp only [respond, requestCode, qTag, left_pair, size_unary]; rfl

theorem respond_length {lo : Nat} (p : Fin lo → Bits (bits z)) (j : Nat)
    (req : Request (User M)) (y : Phase.Answer (User M) (P z) (bits z)) :
    (responseCode S W z (Phase.respond p j req y)).length = (responseCode S W z y).length := by
  cases req with
  | challenge u c =>
    rcases y with (_|_|_|_|_|_) | (_|v)
    all_goals try rfl
    simp only [Phase.respond]
    split <;> simp only [responseCode, labelWord, size_pair, List.length_ofFn]
  | _ => rfl

theorem check_value {V : Suite} (g : Phase.Seen (User M) V) (qs : List (Query (User M)))
    (k : Nat) (ok : DagBound Q (Public.graph (g,∅))) :
    ClientView.checkShadow Q k (pair (cache Q (Phase.Meter.store g)) (logCode qs)) =
      (Cost.check (Public.graph (g,∅)) k qs).value := by
  have dg : (if hasEvent (cache Q (Phase.Meter.store g)) then
      edges (right (cache Q (Phase.Meter.store g))) else repeatTab (Q+2) (viewCode ∅)) =
      dagCode Q (Public.graph (g,∅)) := by
    rw [cache_store, hasEvent_code]
    cases g with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair, dag_row]
      rfl
  simp only [ClientView.checkShadow, right_pair, left_pair, dg]
  exact Bool.eq_iff_iff.mpr ((Inspect.predicate_iff ok qs k).trans
    (Cost.check_iff _ k qs).symm)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
