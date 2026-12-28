module

public import Proofs.BeeKEM.PPT.Frontier.RankPlan
public import Proofs.BeeKEM.PPT.Frontier.RankRender
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Layers (Seat Card card cardEncoding)

theorem block_value {z : Nat} (a : Fin (Phase.Private.count (tape m q r N) z))
    (j : Fin (N z)) :
    Inspect.fairBlock (bitsFor m q z) (N z) j.val (toss a) =
      List.ofFn ((rank (bitsFor m q z)).symm (draw m q r N z a j)) := by
  let b : Fin (N z * 1) := j.cast (Nat.mul_one (N z)).symm
  have index : (finProdFinEquiv.symm b : Fin (N z) × Fin 1).1 = j := Fin.ext (Nat.div_one _)
  have eq := Inspect.fairBlock_value (r := r) (s := bitsFor m q) (N := N) a b
  rw [Sampler.pick, index] at eq
  exact eq

def sheet (m q N : Nat → Nat) (x : Moving.Label) : MaskCode :=
  let z := x.1.1.1.1
  let u := m z+2
  let w := q z+2
  let j := x.2 / (u*w)
  let ij := x.2 % (u*w)
  let v := Inspect.fairBlock (bitsFor m q z) (N z) j x.1.1.2
  render (m z) (q z) x.1.2 v (ij / w) (ij % w)

theorem sheet_value (t : Seat m q (tape m q r N)) (j : Fin (cutCount m q N t.z)) :
    sheet m q N (card t,j.val) = maskBits (tableAt m q r N t.z t.a t.i j) := by
  let w := parts (m t.z) (q t.z) (N t.z) j
  change render (m t.z) (q t.z) t.i.val
    (Inspect.fairBlock (bitsFor m q t.z) (N t.z) w.1.val (toss t.a)) w.2.1.val w.2.2.val = _
  rw [block_value t.a w.1,render_value t.i _ w.2.1 w.2.2]
  rfl

theorem sheet_time (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (sheet m q N) Moving.labelEnc maskEncoding := by
  have c := ComputableInPolyTime.fst cardEncoding encUnary
  have j := ComputableInPolyTime.snd cardEncoding encUnary
  have z := c.fst'.fst'.fst'
  have hm := p.size.members.comp z
  have hq := p.size.queries.comp z
  have w := unary_add' hq (.const 2)
  have step := unary_mul' (unary_add' hm (.const 2)) w
  have ij := unary_mod' j step
  have v := Inspect.fairBlock_time (width_time hm hq) (time.comp z) (unary_div' j step) c.fst'.snd'
  exact render_time hm hq c.snd' v (unary_div' ij w) (unary_mod' ij w)

def printer (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    Moving.Printed (plan m q r N) where
  count := unary_mul' time (unary_mul' (unary_add' p.size.members (.const 2))
    (unary_add' p.size.queries (.const 2)))
  initial x := (sheet m q N x).1
  initTime := (sheet_time p time).fst'
  initValue t j := congrArg Prod.fst (sheet_value t j)
  read x := (sheet m q N x.1).2
  readTime := (sheet_time p time).snd'.comp (ComputableInPolyTime.fst _ _)
  readValue t j _ _ := congrArg Prod.snd (sheet_value t j)
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
