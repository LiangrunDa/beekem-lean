module

public import Proofs.BeeKEM.Security.PhaseRepeatedLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def curve (r d k : Nat) : ℝ :=
  if 0 < k ∧ k ≤ r then 1/2 else if k = r+1 then (1/2)^(d+2) else 0

theorem curve_pos (d : Nat) (hk : 0 < k ∧ k ≤ r+1) : 0 < curve r d k := by
  unfold curve
  split
  · positivity
  next no =>
    rw [ite_eq_left (show k = r+1 by omega)]
    positivity

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem counted_joint (E : Set Ω) (he : MeasurableSet E) (k r d : Nat) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ counted k (ideal (chain r (d+1)) ω.2)} =
      μ.real E * curve r d k := by
  unfold curve
  split
  next ok =>
    simp only [short _ d ok]
    exact bit_at μ E _ _
  next no =>
    split
    next top =>
      subst k
      simp only [critical]
      exact signal_joint μ E he _ (fun _ ↦ true)
    next out =>
      have hk : k = 0 ∨ r+1 < k := by omega
      simp [outside _ d hk]

variable [DecidableEq U] (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (good : (a :: b :: xs).Nodup) (k r d : Nat)

local notation "A" => actor a b xs (chain r (d+1))

include good

theorem ideal_joint (E : Set Ω) (he : MeasurableSet E) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ Game.Accept k true
        ((D.derived f).game.run A k (fun _ ↦ false) ω)} = μ.real E * curve r d k := by
  have eq : {ω | ω.1 ∈ E ∧ Game.Accept k true ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      {ω | ω.1 ∈ E ∧ counted k (ideal (chain r (d+1)) ω.2)} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (ideal_game D f k x t good _)
  rw [eq]
  exact counted_joint μ E he _ _ _

theorem ideal_rate :
    (D.derived f).game.outputProb (law μ (uniform (n+1))) A k true (fun _ ↦ false) =
      curve r d k := by
  simpa [Game.outputProb] using ideal_joint μ D f good k r d Set.univ MeasurableSet.univ

theorem original_rate :
    D.controller.source.game.outputProb (law μ (uniform (n+1))) A k true (fun _ ↦ false) =
      curve r d k := by
  rw [← D.original]
  exact ideal_rate μ D Data.unchanged good k r d

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
