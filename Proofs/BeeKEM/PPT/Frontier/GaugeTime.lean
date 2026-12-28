module

public import Proofs.BeeKEM.PPT.Frontier.GaugeBase
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Gauge

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {f : Tally.Reader}

theorem draw_time (p : Inputs S W m q r) (b : Bool) : IsPPTOn encUnary encBits (draw p b) := by
  have count := p.size.pairs
  have localPair := p.good.time.pair
  unfold draw
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> realize_ppt

private theorem run_time (time : ComputableInPolyTime N encUnary encUnary)
    (fast : Tally.Efficient f) :
    IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun a ↦ run N f a.1.1 a.1.2 a.2) := by
  have pair := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  have count := time.comp pair.fst'
  simp only [run, bind_pure_comp]
  exact IsPPTOn.of_seeded count fast

theorem test_time (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary)
    (fast : Tally.Efficient f) : IsPPT encBool (test p N f) := by
  have z := ComputableInPolyTime.fst encUnary encBits
  have x := ComputableInPolyTime.snd encUnary encBits
  have bound := unary_add' (p.size.queries.comp z) (.const 2)
  refine UniformChoice.isPPTOn_test
    (adversary := fun a i ↦ run N f a.1 (index q a.1 i))
    bound ((draw_time p true).preprocess z) ((draw_time p false).preprocess z) ?_ x
  have prev := ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encUnary) encBits
  have input := ComputableInPolyTime.snd (encProd (encProd encUnary encBits) encUnary) encBits
  have param := prev.fst'.fst'
  have cap := unary_add' (p.size.queries.comp param) (.const 2)
  have k := unary_min.comp ((unary_add' prev.snd' (.const 1)).prod cap)
  exact (run_time time fast).preprocess ((param.prod k).prod input)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Gauge
