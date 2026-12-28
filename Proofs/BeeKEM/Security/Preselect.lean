module

public import Proofs.BeeKEM.Security.Marked
public import Proofs.BeeKEM.Security.GuessLaw
public import Proofs.BeeKEM.Security.PlanB

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory SingleChallenge IdealSecret
open scoped ENNReal

namespace UpdateGuess

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n c m k l : Nat}
    {D : Controller U Ω S R P n} {A : Game.Player U (Controller.Reply n R)}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsProbabilityMeasure μ]

theorem identity (pub : D.Publishes) (budget : D.source.game.Budget A c l)
    (limit : Limit D A c m k) (hk : 1 ≤ k) :
    D.source.game.ki μ A k = ((c*m : Nat) : ℝ) *
      |prob D.source μ A c m k true - prob D.source μ A c m k false| := by
  rw [Game.ki, sum_eq μ pub budget limit hk, ← signed, abs_mul, abs_of_nonneg (by positivity)]

theorem gap_le (pub : D.Publishes) (budget : D.source.game.Budget A c l)
    (limit : Limit D A c m k) (hk : 1 ≤ k) :
    |prob D.source μ A c m k true - prob D.source μ A c m k false| ≤
      D.source.game.ki μ A k := by
  by_cases zero : c = 0 ∨ m = 0
  · rw [prob_zero _ _ _ _ _ _ _ zero, prob_zero _ _ _ _ _ _ _ zero, sub_self, abs_zero]
    exact Game.ki_nonneg
  · have pos : 1 ≤ c*m :=
      Nat.mul_pos (Nat.pos_of_ne_zero (not_or.mp zero).1) (Nat.pos_of_ne_zero (not_or.mp zero).2)
    rw [identity μ pub budget limit hk]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast pos)

end UpdateGuess

namespace PlanB.Protocol

variable {U : Type} [DecidableEq U] {Ω S R : Nat → Type} {P : Nat → Suite}
    {bits : Nat → Nat} [∀ z, MeasurableSpace (Ω z)]
    (D : Protocol U Ω S R P bits) (A : Family.Players U (Answers bits R))

noncomputable def guessed (c m : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  let p := UpdateGuess.prob (D.controller z).source (D.experiment.law z) (A z) (c z) (m z) k
  ENNReal.ofReal |p true - p false|

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]
    {D A} {c m l q : Nat → Nat}

theorem gap_eq_guessed (pub : ∀ z, (D.controller z).Publishes)
    (budget : ∀ z, (D.controller z).source.game.Budget (A z) (c z) (l z))
    (limit : ∀ z k, 1 ≤ k → UpdateGuess.Limit (D.controller z) (A z) (c z) (m z) k)
    (z k : Nat) (hk : 1 ≤ k) :
    D.experiment.gap A z k = ((c z * m z : Nat) : ℝ≥0∞) * D.guessed A c m z k := by
  have id := UpdateGuess.identity (D.experiment.law z) (pub z) (budget z) (limit z k hk) hk
  exact (congrArg ENNReal.ofReal id).trans (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl)

theorem guessed_iff (pub : ∀ z, (D.controller z).Publishes)
    (budget : ∀ z, (D.controller z).source.game.Budget (A z) (c z) (l z))
    (limit : ∀ z k, 1 ≤ k → UpdateGuess.Limit (D.controller z) (A z) (c z) (m z) k)
    (pc : PolyBound c) (pm : PolyBound m) :
    D.experiment.Indistinguishable A ↔ UniformSmall (D.guessed A c m) := by
  constructor
  · intro h
    apply h.2.mono
    intro z k hk
    exact ENNReal.ofReal_le_ofReal (UpdateGuess.gap_le (D.experiment.law z)
      (pub z) (budget z) (limit z k hk) hk)
  · intro h
    exact ⟨D.observable A, (h.mul_poly (pc.mul pm)).mono
      (fun z k hk ↦ le_of_eq (gap_eq_guessed pub budget limit z k hk))⟩

theorem guessed_iff_of_queries (pub : ∀ z, (D.controller z).Publishes)
    (poly : PolyBound q) (queries : ∀ z, Game.QueryBound (A z) (q z)) :
    D.experiment.Indistinguishable A ↔ UniformSmall (D.guessed A q q) :=
  guessed_iff pub (fun z ↦ (queries z).budget _)
    (fun z _ _ ↦ UpdateGuess.of_queries (queries z)) poly poly

end PlanB.Protocol
end Proofs.BeeKEM.Security
