module

public import Proofs.BeeKEM.PPT.Frontier.LearnBook
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Seat card cardEncoding)

variable {P : Nat → Suite} {bits m q r N : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {flex : Bool} {X : Players P bits m q r}

def sheet (u : Trains S flex X) (N : Nat → Nat) (x : Moving.Label) : MaskCode :=
  let z := x.1.1.1.1
  let k := x.1.1.1.2
  let i := x.1.2
  let a := recover (r z) (extra S m q N z) x.1.1.2
  let sample := Inspect.fairBlock (width S m q z) (N z) (x.2 / 4) x.1.1.2
  let bit := decide (x.2 % 4 / 2 = 1)
  let kind := decide (x.2 % 4 % 2 = 1)
  let tr := u.run ((((z,k),a),i),bit,sample)
  chooseCode (m z) (q z) (Varying.height q z) k i tr kind

theorem sheet_value (u : Trains S flex X) (t : Seat m q (tape S m q r N))
    (j : Fin (size N t.z)) :
    sheet u N (card t,j.val) = maskBits (tableAt S flex X N t.z t.k t.a t.i j) := by
  let w := parts (N t.z) j
  let a := (label S m q r N t.z t.a).1
  let seat : Seat m q r := ⟨t.z,t.k,a,t.i,t.j,t.b⟩
  change chooseCode (m t.z) (q t.z) (Varying.height q t.z) t.k t.i.val
    (u.run ((((t.z,t.k),recover (r t.z) (extra S m q N t.z) (toss t.a)),t.i.val),
      direction w.2.1,Inspect.fairBlock (width S m q t.z) (N t.z) w.1.val (toss t.a)))
    (direction w.2.2) = _
  rw [recover_value t.a,block_value t.a w.1]
  erw [u.value seat (direction w.2.1) (draw S m q r N t.z t.a w.1)]
  exact choose_value (Varying.positive q t.z) t.k t.i _ _

theorem sheet_time (p : Inputs S W m q r) (u : Trains S flex X)
    (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (sheet u N) Moving.labelEnc maskEncoding := by
  have c := ComputableInPolyTime.fst cardEncoding encUnary
  have j := ComputableInPolyTime.snd cardEncoding encUnary
  have z := c.fst'.fst'.fst'
  have k := c.fst'.fst'.snd'
  have a := recover_time (p.size.privateBits.comp z) ((extra_time p time).comp z) c.fst'.snd'
  have sample := Inspect.fairBlock_time ((width_time p).comp z) (time.comp z)
    (unary_div' j (.const 4)) c.fst'.snd'
  have w := unary_mod' j (.const 4)
  have bit := (unary_div' w (.const 2)).decide_eq' (.const 1)
  have kind := (unary_mod' w (.const 2)).decide_eq' (.const 1)
  have tr := u.time.comp (((c.fst'.fst'.prod a).prod c.snd').prod (bit.prod sample))
  exact choose_time (p.size.members.comp z) (p.size.queries.comp z) (p.size.height.comp z)
    k c.snd' tr kind

def printer (p : Inputs S W m q r) {flex : Bool} {X : Players P bits m q r}
    (u : Trains S flex X) (time : ComputableInPolyTime N encUnary encUnary) :
    Moving.Printed (plan S flex X N) where
  count := unary_mul' time (.const 4)
  initial x := (sheet u N x).1
  initTime := (sheet_time p u time).fst'
  initValue t j := congrArg Prod.fst (sheet_value u t j)
  read x := (sheet u N x.1).2
  readTime := (sheet_time p u time).snd'.comp (ComputableInPolyTime.fst _ _)
  readValue t j _ _ := congrArg Prod.snd (sheet_value u t j)
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
