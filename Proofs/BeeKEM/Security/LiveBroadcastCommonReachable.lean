module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Machine

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] {n : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (p : Nat) (watch : Watch) (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k r : Nat) (w : Nat → Bool) (vote : Bool → Bool) (good : (a :: b :: xs).Nodup)
    {q : Nat} (room : Broadcast.capacity xs.length p r + 1 ≤ q)
    (ideal : ∀ j : Fin (xs.length+2), w j.val = false) (pos : 0 < k) (le : k ≤ r)
    (μ : Measure Ω)

include good room ideal pos le

theorem joint (requested : U → Bool) (E : Set Ω) :
    let A := (run P n a b xs p r watch vote).player q
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ GroupEvent a b xs p k requested
      ((D.derived f).game.run A k w ω)} =
      if vote (requested a) then μ.real E * (1 / 2)^(xs.length+2) else 0 := by
  intro A
  have shape : {ω | ω.1 ∈ E ∧ GroupEvent a b xs p k requested ((D.derived f).game.run A k w ω)}
      = {ω | ω.1 ∈ E ∧ vote (requested a) = true ∧
          ∀ j < xs.length+2, ω.2 j 0 = marks a b xs requested j} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (score p watch D f k r x t w vote good room ideal pos le requested)
  rw [shape]
  cases yn : vote (requested a) with
  | true =>
    simp only [true_and, ite_true]
    exact first_bits _ _ _ _
  | false => simp

variable [IsProbabilityMeasure μ]

theorem subset_probability (requested : U → Bool) :
    let A := (run P n a b xs p r watch vote).player q
    (law μ (uniform (n+1))).real {ω | GroupEvent a b xs p k requested
      ((D.derived f).game.run A k w ω)} =
      if vote (requested a) then (1 / 2)^(xs.length+2) else 0 := by
  simpa using joint p watch D f k r w vote good room ideal pos le μ requested Set.univ

theorem subset_original (requested : U → Bool) :
    let A := (run P n a b xs p r watch vote).player q
    (law μ (uniform (n+1))).real {ω | GroupEvent a b xs p k requested
      (D.controller.source.game.run A k w ω)} =
      if vote (requested a) then (1 / 2)^(xs.length+2) else 0 := by
  rw [← D.original]
  exact subset_probability p watch D Data.unchanged k r w vote good room ideal pos le μ requested

theorem half :
    let A := (run P n a b xs p r watch id).player q
    (law μ (uniform (n+1))).real {ω | Game.Accept k true ((D.derived f).game.run A k w ω)} =
      1 / 2 := by
  intro A
  have shape : {ω | Game.Accept k true ((D.derived f).game.run A k w ω)} = {ω | ω.2 0 0 = true} := by
    ext ⟨x,t⟩
    exact (selected p watch D f k r x t w id good room ideal pos le).2.1
  rw [shape]
  simpa using Adaptive.bit_law (n := n) μ Set.univ true

theorem half_original :
    let A := (run P n a b xs p r watch id).player q
    (law μ (uniform (n+1))).real {ω | Game.Accept k true (D.controller.source.game.run A k w ω)} =
      1 / 2 := by
  rw [← D.original]
  exact half p watch D Data.unchanged k r w good room ideal pos le μ

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
