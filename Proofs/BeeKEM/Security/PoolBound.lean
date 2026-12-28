module

public import Proofs.BeeKEM.Security.PoolOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool.Delivery

open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {n h N : Nat}
    (D : Delivery P W n h N)

def hkrAt (j : Bool × Fin h) (b : Bool) (t : Tape P (Private P W n h N) N) : Bool :=
  ((D.context j.1 j.2).nike true).run b t

def cpaAt (j : Bool × Fin h) (b : Bool) (t : Tape P (Private P W n h N) N) : Bool :=
  (D.context j.1 j.2).se.run b t

def runH := Averaging.run 1 h (fun _ ↦ h) (Path.plan Prod.mk) D.hkrAt
def runE := Averaging.run 1 h (fun _ ↦ h) (Path.plan Prod.mk) D.cpaAt

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def testH :=
  Path.avg (fun j : Bool × Fin h ↦ hkr (tapes S n h N) ((D.context j.1 j.2).nike true)) Prod.mk

noncomputable def testE :=
  Path.avg (fun j : Bool × Fin h ↦ cpa (tapes S n h N) (D.context j.1 j.2).se) Prod.mk

noncomputable def expense : ℝ :=
  2 * (h : ℝ) * (|Path.diff (D.testH S)| + |Path.diff (D.testE S)|) + D.outputGap S

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem testH_law (b : Bool) :
    ((Averaging.draw 1 h).prod (tapes S n h N N)).real {t | D.runH b t = true} =
      D.testH S b :=
  Averaging.run_law (call := D.hkrAt) (fun _ _ ↦ measurable_of_countable _)
    1 h (fun _ ↦ h) (Path.plan Prod.mk) b

theorem testE_law (b : Bool) :
    ((Averaging.draw 1 h).prod (tapes S n h N N)).real {t | D.runE b t = true} =
      D.testE S b :=
  Averaging.run_law (call := D.cpaAt) (fun _ _ ↦ measurable_of_countable _)
    1 h (fun _ ↦ h) (Path.plan Prod.mk) b

theorem signed :
    Path.diff (D.acceptance S) =
      2 * (h : ℝ) * (Path.diff (D.testH S) + Path.diff (D.testE S)) + Path.diff (D.output S) := by
  rw [← show D.prob S 0 = D.acceptance S from funext (D.first_eq S),
    ← show D.prob S h = D.output S from funext (D.last S)]
  exact Path.telescope
    (fun j : Bool × Fin h ↦ hkr (tapes S n h N) ((D.context j.1 j.2).nike true))
    (fun j : Bool × Fin h ↦ cpa (tapes S n h N) (D.context j.1 j.2).se)
    Prod.mk Prod.mk (D.prob S) (D.signed_step S)

theorem bound :
    |D.acceptance S true - D.acceptance S false| ≤ D.expense S := by
  change |Path.diff (D.acceptance S)| ≤ _
  rw [D.signed S]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (h : ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) le_rfl

theorem bound_with_output {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ}
    [IsProbabilityMeasure γ] {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw S.root D.encode true))
    (hg : MeasurePreserving g γ (Root.outputLaw S.root D.encode false)) :
    |D.acceptance S true - D.acceptance S false| ≤
      2 * (h : ℝ) * (|Path.diff (D.testH S)| + |Path.diff (D.testE S)|) +
        γ.real {x | f x ≠ g x} :=
  (D.bound S).trans (add_le_add le_rfl (D.output_le S hf hg))

end Proofs.BeeKEM.Security.Batch.Pool.Delivery
