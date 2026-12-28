module

public import Proofs.BeeKEM.PPT.Frontier.LayerCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select

variable {m q L r : Nat → Nat} {G : Plans m q (Varying.height q) L r}

def grade (u : Printed G) (x : (Card × Nat) × Word) : Bool :=
  let k := x.1.1.1.1.2
  let log := left (right x.2)
  let guess := readBit (right (right x.2)) 0
  let ok := Inspect.predicate (left x.2) log k && guess
  (ok && Inspect.targeted log x.1.1.2) && decide (u.pick (x.1.1,x.2) = x.1.2)

theorem grade_time (u : Printed G) :
    ComputableInPolyTime (grade u) (encProd (encProd cardEncoding encUnary) encBits) encBool := by
  have seat := ComputableInPolyTime.fst (encProd cardEncoding encUnary) encBits
  have tr := ComputableInPolyTime.snd (encProd cardEncoding encUnary) encBits
  have log := left_time (right_time tr)
  have guess := readBit_time.comp ((right_time (right_time tr)).prod (.const 0))
  have ok := Inspect.predicate_time (left_time tr) log seat.fst'.fst'.fst'.snd'
  have mark := Inspect.targeted_time log seat.fst'.snd'
  have row := u.time.comp (seat.fst'.prod tr)
  exact bool_and' (bool_and' (bool_and' ok guess) mark) (row.decide_eq' seat.snd')

theorem grade_value (u : Printed G) (t : Seat m q r) (a : Fin (L t.z))
    (x : Transcript (User (m t.z))) (h : DagBound (q t.z) x.dag) :
    grade u ((card t,a.val),reportCode (q t.z) x) =
      Select.judge ((G t.z t.k).groups t.a t.i).part t.k t.i a x := by
  rw [Bool.eq_iff_iff, Select.judge_iff]
  simp only [grade, u.value t x h]
  simp only [card, reportCode, left_pair, right_pair, Bool.and_eq_true, Inspect.predicate_iff h,
    Inspect.targeted_iff, decide_eq_true_eq, Fin.val_inj, Select.accept, Screen.Accept, Game.Accept,
    Screen.Marked, Common.Targets, Common.all, true_and]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
