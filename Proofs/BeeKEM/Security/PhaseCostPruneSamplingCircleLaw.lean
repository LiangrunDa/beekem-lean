module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleRun
public import Proofs.BeeKEM.Security.PhaseLearningPruneAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open Growing.All (People second guests covers)
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {m n d j r k : Nat}

open MeasureTheory
open scoped ENNReal
open Growing.RepeatedRecovery.Broadcast.Adaptive (bit_uniform)

section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem two_bits (n : Nat) {i t : Nat} (before : i < t) (b : Bool) :
    (law μ (uniform (n+1))).real {ω | ω.2 i 0 = b ∧ ω.2 t 0 = true} = 1/4 := by
  let F := fun j : Nat ↦ {y : Bits (n+1) | y 0 = if j = i then b else true}
  let picks : Finset Nat := {i,t}
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.2 i 0 = b ∧ ω.2 t 0 = true} =
      (Set.univ : Set Ω) ×ˢ Set.pi (↑picks : Set Nat) F := by
    ext ω
    simp [picks,F,before.ne']
  rw [eq,measureReal_def,law_cylinder _ _ _ _ _ (fun _ _ ↦ (Set.to_countable _).measurableSet),
    measure_univ,one_mul]
  rw [show picks = insert i {t} from rfl,Finset.prod_insert (by simp [before.ne]),
    Finset.prod_singleton,ENNReal.toReal_mul]
  change (uniform (n+1)).real (F i) * (uniform (n+1)).real (F t) = _
  simp only [F,ite_eq_right before.ne',bit_uniform]
  norm_num

variable (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

noncomputable def target (branch : Mark m) : ℝ :=
  match branch with
  | none => 1/2
  | some _ => 1/4

theorem curve (branch : Mark m) :
    (D.derived f).game.outputProb (law μ (uniform (n+1)))
        (dispatch P n m r d branch).player k true (fun _ ↦ false) =
      if 0 < k ∧ k ≤ r then target branch else 0 := by
  have eq : {ω | Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω)} =
      {ω | (0 < k ∧ k ≤ r) ∧ vote branch (fun i ↦ ω.2 i 0) (rounds m d) = true} :=
    Set.ext (ideal D f k r d branch)
  change (law μ (uniform (n+1))).real
    {ω | Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω)} = _
  rw [eq]
  split
  · next wait =>
      simp only [wait,true_and]
      cases branch with
      | none =>
        simpa [vote,target] using LocalCycles.Meter.Binary.vote_rate (n := n) μ (rounds m d) Set.univ
      | some t =>
        have before : 2*t.1.val < rounds m d := by unfold rounds; have := t.1.isLt; omega
        simpa [vote,target] using two_bits μ n before t.2
  · next stale => simp [stale]

omit [IsProbabilityMeasure μ] in
theorem branch_rate (a : People m) (b : Bool) (w : Nat → Bool) :
    (law μ (uniform (n+1))).real {ω | Branch k r d a b (play D f k r d none w ω)} =
      (D.derived f).game.outputProb (law μ (uniform (n+1)))
        (dispatch P n m r d (some (a,b))).player k true w := by
  unfold Game.outputProb
  exact congrArg _ (Set.ext fun ω ↦ (split_score D f k r d a b w ω).symm)

theorem ideal_branch (a : People m) (b : Bool) (wait : 0 < k ∧ k ≤ r) :
    (law μ (uniform (n+1))).real
      {ω | Branch k r d a b (play D f k r d none (fun _ ↦ false) ω)} = 1/4 := by
  rw [branch_rate,curve,ite_eq_left wait,target]

end

section

variable {X : Nat → Type} [∀ z, Fintype (X z)]

theorem simultaneous (existsMark : ∀ z, Nonempty (X z)) (rate : ∀ z, Nat → X z → ℝ)
    (small : ∀ u : ∀ z, X z,
      UniformSmall (fun z k ↦ ENNReal.ofReal |rate z k (u z)|)) :
    ∃ z₀, ∀ z ≥ z₀, ∀ k, 1 ≤ k → ∀ u, |rate z k u| ≤ 1/8 := by
  obtain ⟨ε,tiny,bound⟩ := Advice.uniform_notes existsMark
    (fun z k u ↦ ENNReal.ofReal |rate z k u|) small
  obtain ⟨a,ok⟩ := tiny 1
  refine ⟨max 8 a,?_⟩
  intro z large k positive u
  have left : (8 : ℝ≥0∞) ≤ (z : ℝ≥0∞) ^ 1 := by
    rw [pow_one]
    exact_mod_cast (max_le_iff.mp large).1
  have gap := (le_iSup (fun i ↦ ENNReal.ofReal |rate z k i|) u).trans (bound z k positive)
  have val := (mul_le_mul' left gap).trans (ok z (max_le_iff.mp large).2)
  have real := ENNReal.toReal_mono ENNReal.one_ne_top val
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)] at real
  norm_num at real
  linarith

end

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
