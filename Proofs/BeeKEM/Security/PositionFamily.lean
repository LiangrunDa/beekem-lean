module

public import Proofs.BeeKEM.Security.PositionUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.PlanB.Protocol

open MeasureTheory IdealSecret Position
open scoped ENNReal

variable {U : Type} [DecidableEq U] {Ω S R : Nat → Type} {P : Nat → Suite}
    {bits : Nat → Nat} [∀ z, MeasurableSpace (Ω z)]
    (D : Protocol U Ω S R P bits) (A : Family.Players U (Answers bits R))

noncomputable def positions (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  let r := Position.prob (D.law z) (uniform (bits z)) ((D.controller z).tree (A z) k)
    (Game.Accept k true) (q z)
  ENNReal.ofReal |r true - r false|

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]
    {D A} {q : Nat → Nat} {rank : ∀ z, S z → Nat}
    (num : ∀ z, (D.controller z).Numbered (rank z))
    (queries : ∀ z, Game.QueryBound (A z) (q z))

include num queries

theorem gap_eq_positions (z k : Nat) :
    D.experiment.gap A z k = (q z : ℝ≥0∞) * D.positions A q z k := by
  have eq := (num z).identity (D.law z) (queries z) k
  exact (congrArg ENNReal.ofReal eq).trans (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl)

theorem positions_le (z k : Nat) :
    D.positions A q z k ≤ D.experiment.gap A z k := by
  rw [gap_eq_positions num queries]
  by_cases zero : q z = 0
  · simp only [positions, zero, prob_zero, sub_self, abs_zero, ENNReal.ofReal_zero, zero_le]
  · exact le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.pos_of_ne_zero zero)

theorem positions_iff (poly : PolyBound q) :
    D.experiment.Indistinguishable A ↔ UniformSmall (D.positions A q) := by
  constructor
  · exact fun h ↦ h.2.mono (fun z k _ ↦ positions_le num queries z k)
  · exact fun h ↦ ⟨D.observable A,
      (h.mul_poly poly).mono (fun z k _ ↦ (gap_eq_positions num queries z k).le)⟩

end Proofs.BeeKEM.Security.PlanB.Protocol
