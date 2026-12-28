module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonSubsets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory SingleChallenge

variable {n : Nat} {Ω : Type} [MeasurableSpace Ω]

theorem first_bits (μ : Measure Ω) (E : Set Ω) (N : Nat) (bits : Nat → Bool) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ ∀ j < N, ω.2 j 0 = bits j} =
      μ.real E * (1 / 2)^N := by
  let test (j : Nat) : Set (Bits (n+1)) := {v | v 0 = bits j}
  have meas (j) : MeasurableSet (test j) :=
    (measurableSet_singleton (bits j)).preimage (measurable_pi_apply 0)
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ∀ j < N, ω.2 j 0 = bits j} =
      E ×ˢ Set.pi (↑(Finset.range N)) test := by
    ext ω
    simp [Set.mem_pi, test]
  have half (j) : (uniform (n+1) (test j)).toReal = 1/2 := Adaptive.bit_uniform (bits j)
  rw [eq, measureReal_def, law_cylinder _ _ _ _ _ (fun j _ ↦ meas j), ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  simp only [half, Finset.prod_const, Finset.card_range]
  rfl

variable [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P (n+1)) (f : Transform Ω (n+1)) (p : Nat) (watch : Watch)
    (k r : Nat) (good : (a :: b :: xs).Nodup) (w : Nat → Bool)
    (ideal : ∀ j : Fin (xs.length+2), w j.val = false) (pos : 0 < k) (le : k ≤ r)
    (requested : U → Bool) (μ : Measure Ω)

include good ideal pos le

theorem group_joint (E : Set Ω) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ GroupEvent a b xs p k requested
      ((D.derived f).game.run (playGroup a b xs p watch r (independently a b xs)) k w ω)} =
      μ.real E * (1 / 2)^(xs.length+2) := by
  have shape : {ω | ω.1 ∈ E ∧ GroupEvent a b xs p k requested
      ((D.derived f).game.run (playGroup a b xs p watch r (independently a b xs)) k w ω)} =
      {ω | ω.1 ∈ E ∧ ∀ j < xs.length+2, ω.2 j 0 = marks a b xs requested j} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (selection D f p watch k r good w ideal pos le requested x t)
  rw [shape]
  exact first_bits _ _ _ _

variable [IsProbabilityMeasure μ]

theorem group_law :
    (law μ (uniform (n+1))).real {ω | GroupEvent a b xs p k requested
      ((D.derived f).game.run (playGroup a b xs p watch r (independently a b xs)) k w ω)} =
      (1 / 2)^(xs.length+2) := by
  simpa using group_joint D f p watch k r good w ideal pos le requested μ Set.univ

theorem group_original :
    (law μ (uniform (n+1))).real {ω | GroupEvent a b xs p k requested
      (D.controller.source.game.run (playGroup a b xs p watch r (independently a b xs)) k w ω)} =
      (1 / 2)^(xs.length+2) := by
  rw [← D.original]
  exact group_law D Data.unchanged p watch k r good w ideal pos le requested μ
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
