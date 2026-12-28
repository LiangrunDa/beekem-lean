module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Picker

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] {m n limit : Nat} {a b : User m}
    {xs : List (User m)} (sel : Selector P m limit) (watch : Fin (limit+1) → Watch)
    (vote : Bool → Bool) (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k r : Nat) (w : Nat → Bool) (good : (a :: b :: xs).Nodup)
    {q : Nat} (room : Broadcast.capacity xs.length limit r + 1 ≤ q)
    (ideal : ∀ i : Fin (xs.length+2), w i.val = false) (pos : 0 < k) (le : k ≤ r)
    (μ : Measure Ω)

include room good ideal pos le

theorem joint (requested : User m → Bool) (E : Set Ω) :
    let A := (program a b xs n r sel watch vote).player q
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧
      GroupEvent a b xs (choice sel (D.initial ω.1)).val k requested
        ((D.derived f).game.run A k w ω)} =
      if vote (requested a) then μ.real E * (1/2)^(xs.length+2) else 0 := by
  intro A
  have shape : {ω | ω.1 ∈ E ∧
      GroupEvent a b xs (choice sel (D.initial ω.1)).val k requested ((D.derived f).game.run A k w ω)}
      = {ω | ω.1 ∈ E ∧ vote (requested a) = true ∧
        ∀ i < xs.length+2, ω.2 i 0 = marks a b xs requested i} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (score sel watch vote room D f k w x t good ideal pos le requested)
  rw [shape]
  cases vote (requested a) with
  | true =>
    simp only [true_and, ite_true]
    exact first_bits _ _ _ _
  | false => simp

theorem branch (requested : User m → Bool) (j : Fin (limit+1)) :
    let A := (program a b xs n r sel watch vote).player q
    (law μ (uniform (n+1))).real {ω | choice sel (D.initial ω.1) = j ∧
      GroupEvent a b xs j.val k requested ((D.derived f).game.run A k w ω)} =
      if vote (requested a) then μ.real {x | choice sel (D.initial x) = j} * (1/2)^(xs.length+2) else 0 := by
  intro A
  refine Eq.trans ?_ (joint sel watch vote D f k r w good room ideal pos le μ requested
    {x | choice sel (D.initial x) = j})
  apply congrArg (law μ (uniform (n+1))).real
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun eq ↦ by rw [eq]

variable [IsProbabilityMeasure μ]

theorem half :
    let A := (program a b xs n r sel watch id).player q
    (D.derived f).game.outputProb (law μ (uniform (n+1))) A k true w = 1 / 2 := by
  intro A
  have shape : {ω | Game.Accept k true ((D.derived f).game.run A k w ω)} = {ω | ω.2 0 0 = true} := by
    ext ⟨x,t⟩
    exact (accepted sel watch id room D f k w x t good ideal pos le).2.1
  rw [Game.outputProb, shape]
  simpa using Adaptive.bit_law (n := n) μ Set.univ true

theorem half_original :
    let A := (program a b xs n r sel watch id).player q
    D.controller.source.game.outputProb (law μ (uniform (n+1))) A k true w = 1 / 2 := by
  rw [← D.original]
  exact half sel watch D Data.unchanged k r w good room ideal pos le μ

end Picker
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
