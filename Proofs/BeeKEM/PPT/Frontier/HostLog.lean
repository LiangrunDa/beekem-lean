module

public import Proofs.BeeKEM.PPT.Frontier.ReplayScene

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

open IdealSecret (Bits)

def won (w : Word) := decide (right (right (right w)) = [true])
def logPart (w : Word) := left (right (right w))

def advance (w req out : Word) : Word × Word :=
  let i := (left (right w)).length
  let op := (left (right out)).length
  let seen := left (right (right out))
  let entry := recordCode req op seen
  let next := hostWord (left out) (i + reqCost (left req).length)
    (snocLog (logPart w) entry) (won w)
  (next, right (right (right out)))

def reportGraph (Q : Nat) (st : Word) : Word :=
  if hasEvent (left st) then edges (right (left st)) else repeatTab (Q+2) (viewCode ∅)

def finish (Q : Nat) (w : Word) (guess : Bool) :=
  pair (reportGraph Q (left w)) (pair (logPart w) [guess, won w])

theorem won_value (st : Word) (i : Nat) (log : Word) (win : Bool) :
    won (hostWord st i log win) = win := by
  rw [won, hostWord, right_pair, right_pair, right_pair]
  cases win <;> rfl

theorem logPart_value (st : Word) (i : Nat) (log : Word) (win : Bool) :
    logPart (hostWord st i log win) = log := by
  rw [logPart, hostWord, right_pair, right_pair, left_pair]

theorem no_win {D : Suite} {h n : Nat} (R : Mask M Q) (hh : 0 < h)
    (fill : D.SK) (bk : Select.Book D) (C : Wide.Meter.Cache D M Q h)
    (limit : Nat) (t : Nat → Bits n) (value : Public.Root (User M) D → Bits n)
    (k : Nat) (s : Public.State (User M) D) (req : Request (User M)) :
    (hostCall (Guarded.session R hh fill bk C limit t value) k s req).autoWin = false := by
  simp only [hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
  cases req <;> rfl

variable (S : Setup P bits) (W : Wire P) (z Q : Nat)

theorem advance_value (st : Word) (i : Nat) (log : List (Query (User M))) (win : Bool)
    (req : Request (User M)) (a : PublicAnswer (P z) M (bits z)) (ok : a.autoWin = false) :
    advance (hostWord st i (logCode log) win) (requestCode req) (resultCode S W z Q a) =
      (hostWord (stateCode W z Q a.state) (i + req.cost) (logCode (log ++ [req.record a]))
        (win || a.autoWin), maybeCode (responseCode S W z) a.reply) := by
  rw [advance, logPart_value, won_value, ok, Bool.or_false]
  simp only [hostWord, resultCode, outcome, left_pair, right_pair, unaryWord_length, reqCost_value,
    recordCode_value, snocLog_value]

theorem reportGraph_value (s : Public.State (User M) (P z)) :
    reportGraph Q (stateCode W z Q s) = dagCode Q (Public.graph s) := by
  rw [reportGraph, stateCode, left_pair, hasEvent_code]
  rcases s with ⟨_|g,u⟩
  · rfl
  · simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair, edges_value]
    rfl

theorem finish_value (s : Public.State (User M) (P z)) (i : Nat) (log : List (Query (User M)))
    (win guess : Bool) :
    finish Q (hostWord (stateCode W z Q s) i (logCode log) win) guess =
      reportCode Q ⟨Public.graph s,log,guess,win⟩ := by
  rw [finish, logPart_value, won_value, hostWord, left_pair, reportGraph_value]
  rfl

@[fun_prop] theorem won_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun arg ↦ won (w arg)) enc encBool := (right_time (right_time (right_time hw))).decide_eq' (.const [true])

@[fun_prop] theorem logPart_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun arg ↦ logPart (w arg)) enc encBits := by
  unfold logPart
  fun_prop

@[fun_prop] theorem advance_time {w req out : A → Word}
    (hw : ComputableInPolyTime w enc encBits) (hreq : ComputableInPolyTime req enc encBits)
    (hout : ComputableInPolyTime out enc encBits) :
    ComputableInPolyTime (fun arg ↦ advance (w arg) (req arg) (out arg)) enc (encProd encBits encBits) := by
  have i := length_bits.comp (left_time (right_time hw))
  have op := length_bits.comp (left_time (right_time hout))
  have entry := recordCode_time hreq op (left_time (right_time (right_time hout)))
  have next := unary_add' i (reqCost_time (length_bits.comp (left_time hreq)))
  have log := snocLog_time (logPart_time hw) entry
  exact (hostWord_time (left_time hout) next log (won_time hw)).prod
    (right_time (right_time (right_time hout)))

@[fun_prop] theorem reportGraph_time {q : A → Nat} {st : A → Word}
    (hq : ComputableInPolyTime q enc encUnary) (hst : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun arg ↦ reportGraph (q arg) (st arg)) enc encBits := by
  have s := left_time hst
  exact (hasEvent_time s).ite (edges_time (right_time s))
    (repeatTab_time (unary_add' hq (.const 2)) (.const _))

@[fun_prop] theorem finish_time {q : A → Nat} {w : A → Word} {guess : A → Bool}
    (hq : ComputableInPolyTime q enc encUnary) (hw : ComputableInPolyTime w enc encBits)
    (hguess : ComputableInPolyTime guess enc encBool) :
    ComputableInPolyTime (fun arg ↦ finish (q arg) (w arg) (guess arg)) enc encBits := by
  have flags : ComputableInPolyTime (fun a ↦ [guess a, won (w a)]) enc encBits := by
    have last := (ComputableInPolyTime.cons encBool).comp ((won_time hw).prod (.const []))
    exact (bits_encList_polyTime encBool).2.comp
      ((ComputableInPolyTime.cons encBool).comp (hguess.prod last))
  exact pair_time (reportGraph_time hq (left_time hw)) (pair_time (logPart_time hw) flags)

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
