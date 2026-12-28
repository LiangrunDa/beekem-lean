module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

namespace Binary

open MeasureTheory SingleChallenge
open Growing.All (People second guests covers)
open Growing.RepeatedRecovery.Broadcast.Adaptive (bit_uniform)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

local notation "A" => Program.player (actors P n m r d)
local notation "L" => law μ (uniform (n+1))

noncomputable def ideal (k r d : Nat) : ℝ := if d = 0 ∨ 0 < k ∧ k ≤ r then 1/2 else 0

omit [IsProbabilityMeasure μ] in
theorem vote_rate (E : Set Ω) :
    (L).real {ω | ω.1 ∈ E ∧ ω.2 d 0 = true} = μ.real E * (1/2) := by
  let yes : Set (Bits (n+1)) := {v | v 0 = true}
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ω.2 d 0 = true} =
      E ×ˢ Set.pi (↑({d} : Finset Nat)) (fun _ ↦ yes) := by
    ext ⟨x,t⟩
    simp [yes]
  rw [eq,measureReal_def,law_cylinder _ _ _ _ _
    (fun _ _ ↦ Set.to_countable _ |>.measurableSet),Finset.prod_singleton,ENNReal.toReal_mul]
  exact congrArg (μ.real E * ·) (bit_uniform (n := n) true)

omit [IsProbabilityMeasure μ] in
theorem joint_ideal (E : Set Ω) :
    (L).real {ω | ω.1 ∈ E ∧ Game.Accept k true
      ((D.derived f).game.run A k (fun _ ↦ false) ω)} = μ.real E * ideal k r d := by
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ Game.Accept k true
      ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      {ω | ω.1 ∈ E ∧ (d = 0 ∨ 0 < k ∧ k ≤ r) ∧ ω.2 d 0 = true} := by
    ext ⟨x,t⟩
    unfold actors
    rw [value]
    exact and_congr Iff.rfl (accepted_iff D f (Growing.All.distinct m) k r d
      (picker 0 (second m) (guests m) (n+1)) (fun v ↦ v 0) x t)
  rw [eq,ideal]
  split
  · next gate =>
      simp only [gate,true_and]
      exact vote_rate μ d E
  · next closed => simp [closed]

theorem curve :
    (D.derived f).game.outputProb L A k true (fun _ ↦ false) = ideal k r d := by
  simpa [Game.outputProb] using joint_ideal μ D f k r d Set.univ

theorem original_curve :
    D.controller.source.game.outputProb L A k true (fun _ ↦ false) = ideal k r d := by
  rw [←D.original]
  exact curve μ D Data.unchanged k r d

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
