module

public import Proofs.BeeKEM.Security.Family
public import Proofs.BeeKEM.Security.ScoreIdentity
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

variable {U : Type} [DecidableEq U] {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
  {P : Nat → Suite} {x : Executions U Ω P} {F : Family U Ω S R} {A : Family.Players U R}
  {m n q : Nat → Nat} {ε : Nat → ℝ≥0∞}

namespace Executions

variable {μ : ∀ z, Measure (Ω z)} [∀ z, IsProbabilityMeasure (μ z)]

def Bounded (x : Executions U Ω P) (m n : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b ω, (x z k b ω).Within (m z) (n z)

def Recorded (x : Executions U Ω P) (F : Family U Ω S R) (A : Family.Players U R) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b ω,
    let w := x z k b ω
    let qs := ((F.game z).run (A z) k (fun _ ↦ b) ω).log
    RecordsAdds w.net w.seen qs ∧
      ∀ i ∈ w.seen, w.net.isUpdate i = true → IsUpdate qs i

theorem Recorded.bounded (h : x.Recorded F A) (limit : ∀ z, Game.QueryBound (A z) (q z)) :
    x.Bounded q q := by
  intro z k hk b ω
  exact (limit z).within (h z k hk b ω).1 (h z k hk b ω).2

def Observable (x : Executions U Ω P) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, MeasurableSet {ω | ¬ (x z k b ω).Correct}

theorem correct (meas : x.Observable) (budget : x.Bounded m n)
    (calls : ∀ z k, 1 ≤ k → ∀ b j, j < m z * (2 * n z + 1) →
      μ z {ω | (x z k b ω).ErrorAt j} ≤ ε z)
    (updates : PolyBound m) (adds : PolyBound n) (small : Negligible ε) : x.Correct μ := by
  refine ⟨inferInstance, meas, _, small.mul_poly (updates.failure_factor adds), ?_⟩
  intro z k hk b
  exact Sample.failure_bound (μ z) (x z k b) _ (ε z)
    (fun ω ↦ Sample.calls_le (budget z k hk b ω)) (calls z k hk b)

theorem correct_of_law [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSpace ((P z).DK × (P z).Coins)]
    {ν : ∀ z, Measure ((P z).DK × (P z).Coins)}
    (meas : x.Observable) (budget : x.Bounded m n)
    (law : ∀ z k, 1 ≤ k → ∀ b j, j < m z * (2 * n z + 1) →
      Sample.UsesLaw (μ z) (x z k b) j (ν z))
    (fixed : ∀ z, FixedMessageCorrect (P z) (ν z) (ε z))
    (updates : PolyBound m) (adds : PolyBound n) (small : Negligible ε) : x.Correct μ :=
  correct meas budget (fun z k hk b j hj ↦ (law z k hk b j hj).error_le (fixed z))
    updates adds small

theorem perfect (ok : ∀ z k, 1 ≤ k → ∀ b ω, ∀ e ∈ (x z k b ω).calls, e.ok) :
    x.Correct μ := by
  have h (z k : Nat) (hk : 1 ≤ k) (b : Bool) :
      {ω | ¬ (x z k b ω).Correct} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω bad
    exact bad (Network.correctness (x z k b ω).closed (x z k b ω).honest
      (Network.ok_iff.mpr (ok z k hk b ω)))
  refine ⟨inferInstance, fun z k hk b ↦ ?_, _, Negligible.zero, fun z k hk b ↦ ?_⟩
  · rw [h z k hk b]
    exact MeasurableSet.empty
  · simp [failure, h z k hk b]

end Executions

namespace Family

noncomputable def excess (F : Family U Ω S R) (A : Players U R) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((F.game z).advantage (F.law z) (A z) k - 1/2)

theorem excess_bound (meas : F.Observable A)
    (aligned : ∀ z, (F.game z).Checks (A z) (x z)) (z k : Nat) (hk : 1 ≤ k) :
    F.excess A z k ≤ F.gap A z k / 2 +
      (x.failure F.law z k true + x.failure F.law z k false) / 2 := by
  have le := Game.score_le_ki_of_checks (μ := F.law z) (meas z k hk false) (aligned z) hk
  rw [add_assoc] at le
  have le' := sub_le_iff_le_add'.mpr le
  apply (ENNReal.ofReal_le_ofReal le').trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal]
  exact le_rfl

theorem Indistinguishable.excess_small (ki : F.Indistinguishable A) (correct : x.Correct F.law)
    (aligned : ∀ z, (F.game z).Checks (A z) (x z)) : UniformSmall (F.excess A) := by
  obtain ⟨ε, small, error⟩ := correct.2.2
  have control : UniformSmall (fun z _ ↦ ε z) := ⟨ε, small, fun _ _ _ ↦ le_rfl⟩
  apply (ki.2.add control).mono
  intro z k hk
  apply (excess_bound ki.1 aligned z k hk).trans
  refine add_le_add ENNReal.half_le_self ?_
  have both := add_le_add (error z k hk true) (error z k hk false)
  exact (ENNReal.div_le_div_right both 2).trans_eq (by rw [ENNReal.add_div, ENNReal.add_halves])

end Family
end Proofs.BeeKEM.Security
