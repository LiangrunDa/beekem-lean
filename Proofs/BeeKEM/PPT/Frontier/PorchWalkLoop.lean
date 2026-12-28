module

public import Proofs.BeeKEM.PPT.Frontier.PorchWalkCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Inspect (qTag qWho qTag_time qWho_time)
open Intake

abbrev Point := Input × Nat
def pointEnc := encProd encoding encUnary

def hop (a : Driver) (x : Point) (state : Word) : Word :=
  if left state = [true] then
    let s := right state
    let cmd := a.move s
    if cmd.1 then state else
      if qTag cmd.2.2 = 5 then
        let i := qWho cmd.2.2
        if x.2 = i then absent else present (a.resume (s, reply x.1 i))
      else state
  else state

def step (a : Driver) (c d : Nat) (x : Point) (s : Word) :=
  (hop a x s).take (cap c d x.1)

def live (w : Word) := decide (left w = [true])

def test (q : Nat → Nat) (a : Driver) (c d : Nat) (x : Point) : Bool :=
  let start := (present (a.boot (ready x.1))).take (cap c d x.1)
  live ((step a c d x)^[q x.1.1.1.1.1 + 1] start)

def run (m q : Nat → Nat) (a : Driver) (c d : Nat) (x : Input) : Word :=
  bitTab (m x.1.1.1.1 + 1) fun j ↦ test q a c d (x,j)

variable {a : Driver}

theorem hop_time (ha : a.Time) :
    ComputableInPolyTime (fun y : Point × Word ↦ hop a y.1 y.2)
      (encProd pointEnc encBits) encBits := by
  have x := ComputableInPolyTime.fst pointEnc encBits
  have input := (ComputableInPolyTime.fst encoding encUnary).comp x
  have j := (ComputableInPolyTime.snd encoding encUnary).comp x
  have st := ComputableInPolyTime.snd pointEnc encBits
  have s := right_time st
  have cmd := ha.move.comp s
  have req := cmd.snd'.snd'
  have i := qWho_time req
  have y := reply_time.comp (input.prod i)
  have next := present_time (ha.resume.comp (s.prod y))
  have ask := (j.decide_eq' i).ite_decide (.const absent) next
  have go := ((qTag_time req).decide_eq' (.const 5)).ite_decide ask st
  exact ((left_time st).decide_eq' (.const [true])).ite_decide (cmd.fst'.ite st go) st

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem test_time (p : Inputs S W m q r) (ha : a.Time) (c d : Nat) :
    ComputableInPolyTime (test q a c d) pointEnc encBool := by
  have input := ComputableInPolyTime.fst encoding encUnary
  have z := head_time.fst'.fst'.fst'.comp input
  have count := unary_add' (p.size.queries.comp z) (.const 1)
  have limit := (cap_time c d).comp input
  have start := take_time (present_time (ha.boot.comp (ready_time.comp input))) limit
  have next := take_time (hop_time ha) (limit.comp (ComputableInPolyTime.fst pointEnc encBits))
  have loop : ComputableInPolyTime (fun x : Point ↦
      (step a c d x)^[q x.1.1.1.1.1 + 1]
        ((present (a.boot (ready x.1))).take (cap c d x.1))) pointEnc encBits := by
    refine iterateWith (step := step a c d) id' count start next limit.polyBounded_length ?_
    intro x i _
    rw [TreeStack.size_unary]
    cases i with
    | zero => exact List.length_take_le _ _
    | succ i =>
      rw [Function.iterate_succ_apply']
      exact List.length_take_le _ _
  exact (left_time loop).decide_eq' (.const [true])

theorem run_time (p : Inputs S W m q r) (ha : a.Time) (c d : Nat) :
    ComputableInPolyTime (run m q a c d) encoding encBits :=
  bitTab_time (f := fun x j ↦ test q a c d (x,j))
    (unary_add' (p.size.members.comp head_time.fst'.fst'.fst') (.const 1)) (test_time p ha c d)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
