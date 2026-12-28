module

public import Proofs.BeeKEM.PPT.Frontier.GaugeEnergy
public import Proofs.BeeKEM.PPT.Frontier.GaugeLaw
public import Proofs.BeeKEM.PPT.Frontier.GaugeTime

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open scoped NNReal

namespace Gauge

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {f : Tally.Reader}

noncomputable def score (p : Inputs S W m q r) (t : PPT.Test) (z : Nat) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage ((draw p true z).eval.bind (t z)) ((draw p false z).eval.bind (t z))

noncomputable def probe (p : Inputs S W m q r) (N : Nat → Nat)
    (f : Tally.Reader) : PPT.Test :=
  fun z w ↦ (test p N f z w).eval

theorem probe_time (p : Inputs S W m q r)
    (time : ComputableInPolyTime N encUnary encUnary) (fast : Tally.Efficient f) :
    IsPPTTest (probe p N f) :=
  isPPTTest_eval.mpr (test_time p time fast)

theorem score_eq (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader) (z : Nat) :
    (score p (probe p N f) z : ℝ) = energy q (Tally.gap S W N f) z := by
  have eq : score p (probe p N f) z = advantage p (test p N f) z := by
    simp only [score,advantage,ProbComp.eval_bind]
    rfl
  rw [eq,advantage,test,UniformChoice.advantage_eq]
  simp only [energy,span,NNReal.coe_div,NNReal.coe_sum,NNReal.coe_pow,
    NNReal.coe_natCast,run_gap,sq_abs]
  rfl

theorem score_iff (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader) :
    Cslib.Crypto.Negligible (score p (probe p N f)) ↔
      UniformSmall (Residual.magnitude (Family.cut q (Tally.gap S W N f))) := by
  rw [PPT.negligible_iff, ← energy_iff (bounded p.size.queries)]
  simp only [ENNReal.coe_nnreal_eq,score_eq]

theorem score_bound (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader)
    (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :
    Tally.gap S W N f z k ^ 2 ≤ span q z * (score p (probe p N f) z : ℝ) := by
  rw [score_eq]
  exact square_le _ _ _ pos le

end Gauge

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
