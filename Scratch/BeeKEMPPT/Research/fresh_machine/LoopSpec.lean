import Scratch.BeeKEMPPT.Research.fresh_machine.LoopBudget
import Scratch.BeeKEMPPT.Research.global.TrialRead

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

open Record Record.Original

structure Scene (D : Suite) (M Q n : ℕ) where
  I : Public.Inputs (User M) D
  k : ℕ
  i : Wide.Slot Q
  t : ℕ → Bits n
  pad : Bits n
  out : Public.Root (User M) D → Bits n
  N : ℕ
  pairs : Pairs D N
  post : Bool
  y : Bits n

namespace Scene

variable {D : Suite} {M Q n : ℕ} (H : Scene D M Q n)

abbrev State (D : Suite) (M : ℕ) := Public.State (User M) D
abbrev Answer (D : Suite) (M n : ℕ) := Controller.Reply n (Reply (User M) D)
abbrev Player (D : Suite) (M n : ℕ) := Strategy (User M) (Answer D M n)

def peek (s : State D M) (req : Request (User M)) :=
  if H.post then none else Original.inspect H.i s req

def datum := if H.post then H.y else H.pad

def response (passed : Bool) (s : State D M) (req : Request (User M)) :=
  if H.post && !Original.ready H.I H.k H.pairs s req then none
  else Public.move H.i.val H.t H.pad H.datum H.out (H.post && passed) req (H.I.plain H.k s req)

def priorLog (log : List (Query (User M))) (u : Transcript (User M)) : Transcript (User M) :=
  ⟨u.dag, log ++ u.log, u.guess, false⟩

def result (code : Sender D M → Word) (s : State D M)
    (log : List (Query (User M))) (passed : Bool) (v : Player D M n) : Word :=
  if H.post then
    [Wide.judge H.k ((Original.finish H.I H.k H.i H.t H.pad H.out H.pairs H.y passed s v).map
      (priorLog log))]
  else
    maybeCode code (Original.seek H.I H.k H.i H.t H.pad H.out s v)

theorem priorLog_step (s : State D M) (log : List (Query (User M))) (r : Request (User M))
    (tr : Transcript (User M)) :
    priorLog log (tr.record r (H.I.plain H.k s r)) =
      priorLog (log ++ [r.record (H.I.plain H.k s r)]) tr := by
  simp [priorLog,Transcript.record]

theorem result_ask (code : Sender D M → Word) (s : State D M)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M))
    (next : Answer D M n → Player D M n) :
    H.result code s log passed (.ask req next) =
      match H.peek s req with
      | some v => present (code v)
      | none =>
        match H.response passed s req with
        | none => if H.post then [false] else absent
        | some v =>
          let a := H.I.plain H.k s req
          H.result code a.state (log ++ [req.record a]) v.1 (next v.2) := by
  cases post : H.post
  · simp only [result,peek,response,datum,post,Bool.false_eq_true,ite_false,Bool.false_and,
      Original.seek]
    cases Original.inspect H.i s req with
    | some x => rfl
    | none =>
      cases Public.move H.i.val H.t H.pad H.pad H.out false req (H.I.plain H.k s req) <;> rfl
  simp only [result,peek,response,datum,post,ite_true,Bool.true_and,Original.finish]
  cases ready : Original.ready H.I H.k H.pairs s req with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true,ite_false,ite_true]
    cases Public.move H.i.val H.t H.pad H.y H.out passed req (H.I.plain H.k s req) with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, Option.map_map,Function.comp_def,priorLog_step]

theorem ready_short (s : State D M) (req : Request (User M)) :
    Original.ready H.I H.k H.pairs s (shortRequest Q req) =
      Original.ready H.I H.k H.pairs s req := by
  cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

theorem peek_short (s : State D M) (req : Request (User M)) :
    H.peek s (shortRequest Q req) = H.peek s req := by
  rcases s with ⟨_ | g, u⟩ <;> cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

theorem response_short (passed : Bool) (s : State D M) (req : Request (User M))
    (room : Public.boundary s.1 ≤ Q+2) :
    H.response passed s (shortRequest Q req) = H.response passed s req := by
  simp only [response,ready_short,shortRequest_plain H.I H.k s req room,
    Public.move,shortRequest_cost]

theorem result_stop (code : Sender D M → Word) (s : State D M) (log : List (Query (User M)))
    (passed guess : Bool) (hg : DagBound Q (Public.graph s)) :
    H.result code s log passed (.stop guess) =
      if H.post then
        [(passed && Inspect.predicate (dagCode Q (Public.graph s)) (logCode log) H.k) && guess]
      else absent := by
  cases h : H.post
  · simp only [result, h, Bool.false_eq_true, ite_false, Original.seek]
    rfl
  simp only [result,h,ite_true,Original.finish]
  cases passed
  · rfl
  simp only [ite_true,Option.map_some,Bool.true_and]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Wide.judge_iff,Option.some.injEq,exists_eq_left',Game.Accept,priorLog,List.append_nil,
    Bool.and_eq_true,Inspect.predicate_iff hg]

end Scene

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop
