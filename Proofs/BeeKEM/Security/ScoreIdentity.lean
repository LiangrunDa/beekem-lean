module

public import Proofs.BeeKEM.Security.Functional
public import Proofs.BeeKEM.Security.Indistinguishability

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory

variable {U Ω S R : Type} [MeasurableSpace Ω]
  {G : Game U Ω S R} {A : Player U R} {μ : Measure Ω} {κ : Nat}

noncomputable def safeProb (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (κ : Nat)
    (b : Bool) : ℝ :=
  μ.real {ω | let t := G.run A κ (fun _ ↦ b) ω
              BeePred t.dag κ t.log}

noncomputable def extraWin (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (κ : Nat)
    (b : Bool) : ℝ :=
  μ.real {ω | let t := G.run A κ (fun _ ↦ b) ω
              BeePred t.dag κ t.log ∧ t.autoWin = true ∧ t.guess ≠ b}

section Finite

variable [IsFiniteMeasure μ]

theorem safeProb_eq (b bit : Bool)
    (meas : MeasurableSet {ω | Accept κ bit (G.run A κ (fun _ ↦ b) ω)}) :
    G.safeProb μ A κ b =
      G.outputProb μ A κ false (fun _ ↦ b) + G.outputProb μ A κ true (fun _ ↦ b) := by
  let t := G.run A κ (fun _ ↦ b)
  have split : {ω | BeePred (t ω).dag κ (t ω).log} =
      {ω | Accept κ false (t ω)} ∪ {ω | Accept κ true (t ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Accept]
    cases (t ω).guess <;> simp
  have disj : Disjoint {ω | Accept κ false (t ω)} {ω | Accept κ true (t ω)} := by
    apply Set.disjoint_left.mpr
    intro ω hz ho
    exact Bool.false_ne_true (hz.2.symm.trans ho.2)
  unfold safeProb outputProb
  rw [split]
  cases bit with
  | false => exact measureReal_union' disj meas
  | true => exact measureReal_union disj meas

theorem success_eq (b : Bool)
    (meas : MeasurableSet {ω | Accept κ b (G.run A κ (fun _ ↦ b) ω)}) :
    G.success μ A κ b = G.outputProb μ A κ b (fun _ ↦ b) + G.extraWin μ A κ b := by
  let t := G.run A κ (fun _ ↦ b)
  let extra := {ω | BeePred (t ω).dag κ (t ω).log ∧
    (t ω).autoWin = true ∧ (t ω).guess ≠ b}
  have split : {ω | Wins κ b (t ω)} = {ω | Accept κ b (t ω)} ∪ extra := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Wins, Accept, extra]
    by_cases h : (t ω).guess = b <;> simp [h]
  have disj : Disjoint {ω | Accept κ b (t ω)} extra :=
    Set.disjoint_left.mpr fun _ hit miss ↦ miss.2.2 hit.2
  unfold success
  rw [split]
  exact measureReal_union' disj meas

theorem score_identity
    (meas : ∀ b, MeasurableSet {ω | Accept κ b (G.run A κ (fun _ ↦ b) ω)}) :
    G.advantage μ A κ = (G.safeProb μ A κ false +
      G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false) +
      G.extraWin μ A κ true + G.extraWin μ A κ false) / 2 := by
  rw [advantage, success_eq true (meas true), success_eq false (meas false),
    safeProb_eq false false (meas false)]
  ring

theorem ki_eq_adjusted
    (meas : ∀ b, MeasurableSet {ω | Accept κ b (G.run A κ (fun _ ↦ b) ω)}) :
    G.ki μ A κ = |2 * G.advantage μ A κ - G.safeProb μ A κ false -
      G.extraWin μ A κ true - G.extraWin μ A κ false| := by
  rw [ki, score_identity meas]
  congr 1
  ring

theorem automatic_le_failure [DecidableEq U] {P : Suite}
    {samples : Nat → Bool → Ω → Sample U P}
    (aligned : G.Checks A samples) (hk : 1 ≤ κ) (b : Bool) :
    G.automatic μ A κ b ≤ μ.real {ω | ¬ (samples κ b ω).Correct} :=
  measureReal_mono fun ω h ↦ (aligned κ hk b ω h.1 h.2).not_correct

end Finite

variable [IsProbabilityMeasure μ]

theorem score_le_ki (meas : MeasurableSet {ω | Accept κ true (G.run A κ (fun _ ↦ false) ω)}) :
    G.advantage μ A κ ≤ 1/2 + G.ki μ A κ / 2 +
      (G.automatic μ A κ true + G.automatic μ A κ false) / 2 := by
  have nonauto : G.outputProb μ A κ true (fun _ ↦ true) +
      G.outputProb μ A κ false (fun _ ↦ false) ≤ 1 + G.ki μ A κ := by
    calc
      _ = (G.outputProb μ A κ false (fun _ ↦ false) + G.outputProb μ A κ true (fun _ ↦ false)) +
          (G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false)) := by
        ring
      _ ≤ _ := add_le_add (disjoint_scores _ meas) (le_abs_self _)
  unfold advantage
  apply le_trans (div_le_div_of_nonneg_right (add_le_add (score_le true) (score_le false))
    zero_le_two)
  rw [add_add_add_comm, add_div, ← add_div (1 : ℝ)]
  exact add_le_add (div_le_div_of_nonneg_right nonauto zero_le_two) le_rfl

theorem score_normalized
    (meas : MeasurableSet {ω | Accept κ true (G.run A κ (fun _ ↦ false) ω)})
    (legal : G.safeProb μ A κ false = 1) (zero : ∀ b, G.automatic μ A κ b = 0) :
    |2 * G.advantage μ A κ - 1| = G.ki μ A κ := by
  have wins (b : Bool) : G.success μ A κ b = G.outputProb μ A κ b (fun _ ↦ b) := by
    apply le_antisymm
    · simpa only [zero b, add_zero] using score_le (G := G) (μ := μ) (A := A) (κ := κ) b
    · exact measureReal_mono fun _ h ↦ ⟨h.1, .inr h.2⟩
  rw [safeProb_eq false true meas] at legal
  rw [advantage, wins, wins, ← legal, ki]
  congr 1
  ring

variable [DecidableEq U] {P : Suite} {samples : Nat → Bool → Ω → Sample U P}

theorem score_le_ki_of_checks
    (meas : MeasurableSet {ω | Accept κ true (G.run A κ (fun _ ↦ false) ω)})
    (aligned : G.Checks A samples) (hk : 1 ≤ κ) :
    G.advantage μ A κ ≤ 1/2 + G.ki μ A κ / 2 +
      (μ.real {ω | ¬ (samples κ true ω).Correct} +
        μ.real {ω | ¬ (samples κ false ω).Correct}) / 2 := by
  apply (score_le_ki meas).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (automatic_le_failure aligned hk true) (automatic_le_failure aligned hk false))
    zero_le_two)

theorem score_normalized_of_checks
    (meas : MeasurableSet {ω | Accept κ true (G.run A κ (fun _ ↦ false) ω)})
    (aligned : G.Checks A samples) (hk : 1 ≤ κ)
    (legal : ∀ ω,
      let t := G.run A κ (fun _ ↦ false) ω
      BeePred t.dag κ t.log)
    (correct : ∀ b ω, (samples κ b ω).Correct) :
    |2 * G.advantage μ A κ - 1| = G.ki μ A κ := by
  apply score_normalized meas
  · unfold safeProb
    rw [← probReal_univ (μ := μ)]
    congr 1
    exact Set.eq_univ_of_forall legal
  · intro b
    refine le_antisymm ((automatic_le_failure aligned hk b).trans_eq ?_) measureReal_nonneg
    simp [correct b]

end Proofs.BeeKEM.Security.Game
