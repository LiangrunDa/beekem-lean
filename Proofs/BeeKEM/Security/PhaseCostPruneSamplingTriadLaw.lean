module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriadRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {n d j r k : Nat}

open MeasureTheory
open scoped ENNReal
open Growing.RepeatedRecovery.Broadcast.Adaptive (bit_uniform)

section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem two_bits (n d : Nat) (b : Bool) :
    (law μ (uniform (n+1))).real {ω | ω.2 0 0 = b ∧ ω.2 (d+6) 0 = true} = 1/4 := by
  let F := fun i : Nat ↦ {y : Bits (n+1) | y 0 = if i = 0 then b else true}
  let picks : Finset Nat := {0,d+6}
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.2 0 0 = b ∧ ω.2 (d+6) 0 = true} =
      (Set.univ : Set Ω) ×ˢ Set.pi (↑picks : Set Nat) F := by
    ext ω
    simp [picks,F]
  rw [eq,measureReal_def,law_cylinder _ _ _ _ _ (fun _ _ ↦ (Set.to_countable _).measurableSet),
    measure_univ,one_mul]
  have diff : (0 : Nat) ≠ d+6 := by omega
  rw [show picks = insert 0 {d+6} from rfl,Finset.prod_insert (by simp),
    Finset.prod_singleton,ENNReal.toReal_mul]
  change (uniform (n+1)).real (F 0) * (uniform (n+1)).real (F (d+6)) = _
  simp only [F,ite_eq_right diff.symm,bit_uniform]
  norm_num

noncomputable def target (branch : Option Bool) : ℝ :=
  match branch with
  | none => 1/2
  | some _ => 1/4

variable (D : Data Member Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

theorem curve (branch : Option Bool) :
    (D.derived f).game.outputProb (law μ (uniform (n+1)))
        (dispatch P n r d branch).player k true (fun _ ↦ false) =
      if 0 < k ∧ k ≤ r then target branch else 0 := by
  have eq : {ω | Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω)} =
      {ω | (0 < k ∧ k ≤ r) ∧ vote branch (ω.2 0 0) (ω.2 (d+6) 0) = true} :=
    Set.ext (ideal D f k r d branch)
  change (law μ (uniform (n+1))).real
    {ω | Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω)} = _
  rw [eq]
  split
  · next wait =>
      simp only [wait,true_and]
      cases branch with
      | none => simpa [vote,target] using LocalCycles.Meter.Binary.vote_rate (n := n) μ (d+6) Set.univ
      | some b => simpa [vote,target] using two_bits μ n d b
  · next stale => simp [stale]

omit [IsProbabilityMeasure μ] in
theorem branch_rate (b : Bool) (w : Nat → Bool) :
    (law μ (uniform (n+1))).real {ω | Branch k r d b (play D f k r d none w ω)} =
      (D.derived f).game.outputProb (law μ (uniform (n+1)))
        (dispatch P n r d (some b)).player k true w := by
  unfold Game.outputProb
  exact congrArg _ (Set.ext fun ω ↦ (split_score D f k r d b w ω).symm)

end

section

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]

theorem close {F : Family U Ω S R} {A : Family.Players U R}
    (ki : UniformSmall (F.gap A)) :
    ∃ z₀, ∀ z ≥ z₀, ∀ k, 1 ≤ k →
      (F.game z).outputProb (F.law z) (A z) k true (fun _ ↦ false) - 1/8 ≤
        (F.game z).outputProb (F.law z) (A z) k true (fun _ ↦ true) := by
  obtain ⟨ε,small,bound⟩ := ki
  obtain ⟨a,ok⟩ := small 1
  refine ⟨max 8 a,?_⟩
  intro z large k positive
  have left : (8 : ℝ≥0∞) ≤ (z : ℝ≥0∞) ^ 1 := by
    rw [pow_one]
    exact_mod_cast (max_le_iff.mp large).1
  have rate := (mul_le_mul' left (bound z k positive)).trans (ok z (max_le_iff.mp large).2)
  have real := ENNReal.toReal_mono ENNReal.one_ne_top rate
  rw [ENNReal.toReal_mul,Family.gap,ENNReal.toReal_ofReal Game.ki_nonneg] at real
  norm_num at real
  unfold Game.ki at real
  linarith [neg_le_abs ((F.game z).outputProb (F.law z) (A z) k true (fun _ ↦ true) -
    (F.game z).outputProb (F.law z) (A z) k true (fun _ ↦ false))]

end

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad
