module

public import Proofs.BeeKEM.PPT.Frontier.PoolClass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Seat card cardEncoding)
open Neighborhood (Coord value)
open Lottery.AddressSampler (rank)

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {flex : Bool} {X : Players P bits m q r}

def signalRun (C : Classifier d) (u : Trains S flex X) (y : Input) : Bool :=
  let z := y.1.1.1.1
  let tr := u.run (y.1,decide (y.2.1 % 2 = 1),y.2.2.1)
  let bucket := C.run (y.1,tr) % (d z + 1)
  (accept m q (y.1,tr) && decide (y.2.1 / 2 = bucket)) &&
    Ranking.needed (m z) (q z) (Varying.height q z) y.1.2 tr y.2.2.2

theorem signalRun_time (p : Inputs S W m q r) (C : Classifier d) (u : Trains S flex X) :
    ComputableInPolyTime (signalRun C u) encoding encBool := by
  let inner := encProd encUnary (encProd encBits encUnary)
  have seat := ComputableInPolyTime.fst cardEncoding inner
  have rest := ComputableInPolyTime.snd cardEncoding inner
  have z := seat.fst'.fst'.fst'
  have l := rest.fst'
  have bit := (unary_mod' l (.const 2)).decide_eq' (.const 1)
  have tr := u.time.comp (seat.prod (bit.prod rest.snd'.fst'))
  have check := accept_time p.size
  unfold Moving.Gate.Fast at check
  have valid := check.comp (seat.prod tr)
  have bucket := unary_mod' (C.time.comp (seat.prod tr)) (unary_add' (C.size.comp z) (.const 1))
  have idx := (unary_div' l (.const 2)).decide_eq' bucket
  have need := Ranking.needed_time (p.size.members.comp z) (p.size.queries.comp z)
    (p.size.height.comp z) seat.snd' tr rest.snd'.snd'
  exact bool_and' (bool_and' valid idx) need

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem signalRun_value (C : Classifier d) (u : Trains S flex X) (lim : Bounded X)
    (t : Seat m q r) (l : Fin (count d t.z)) (v : Draws S m q t.z) (c : Coord (m t.z) (q t.z)) :
    signalRun C u (card t,l.val,List.ofFn ((rank _).symm v),(finSumFinEquiv c).val) =
      value (signal C S flex X t.z t.k t.a t.i l v) c := by
  let bit := direction (parts d t.z l).2
  let x := actual S flex X t.z t.k t.a t.i bit v
  let sh := shadow S flex X t.z t.k t.a t.i bit v
  let keep : Bool := accept m q (card t,reportCode (q t.z) sh) &&
    decide ((parts d t.z l).1.val = C.run (card t,reportCode (q t.z) sh) % (d t.z+1))
  have cond : keep = true ↔ Good S flex X t.z t.k t.a t.i bit v ∧
      (parts d t.z l).1 = group C t.z t.k t.a t.i x := by
    dsimp only [keep,sh]
    rw [Bool.and_eq_true,decide_eq_true_eq]
    erw [accept_shadow (S := S) (flex := flex) lim t.z t.k (toss t.a) t.a t.i bit v]
    refine and_congr_right fun good ↦ ?_
    rw [Training.shadow_eq lim good.1,← Fin.val_inj]
    rfl
  dsimp only [signalRun]
  erw [u.value t bit v]
  change (keep && Ranking.needed (m t.z) (q t.z) (Varying.height q t.z) t.i.val
    (reportCode (q t.z) sh) (finSumFinEquiv c).val) = _
  dsimp only [signal]
  split
  · rename_i yes
    have good : Good S flex X t.z t.k t.a t.i bit v := yes.1
    have run : Replay.RealLog (q t.z) (Varying.positive q t.z) t.k x := real_log lim
    rw [cond.mpr yes,Bool.true_and]
    dsimp only [sh]
    rw [Training.shadow_eq lim good.1]
    exact Bool.eq_iff_iff.mpr ((Ranking.needed_iff (Varying.positive q t.z) t.k t.i x
      (Ranking.dag_bound run) run good.1 c).trans TracePlan.mem_chosen)
  · rename_i no
    rw [Bool.eq_false_iff.mpr (mt cond.mp no),Bool.false_and]
    cases c <;> rfl

def generateSignals (p : Inputs S W m q r) (C : Classifier d) {flex : Bool}
    {X : Players P bits m q r} (u : Trains S flex X) (lim : Bounded X) :
    Program (signal C S flex X) where
  cardTime := unary_mul' (unary_add' C.size (.const 1)) (.const 2)
  run := signalRun C u
  time := signalRun_time p C u
  correct := signalRun_value C u lim

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training.Pool
