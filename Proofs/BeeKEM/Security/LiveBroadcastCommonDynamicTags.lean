module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Picker

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] {m n limit : Nat} {a b : User m}
    {xs : List (User m)} (which : Ω → Selector P m limit)
    (watch : Fin (limit+1) → Watch) (vote : Bool → Bool)
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k r : Nat) (w : Nat → Bool) (good : (a :: b :: xs).Nodup)
    {q : Nat} (room : Broadcast.capacity xs.length limit r + 1 ≤ q)
    (ideal : ∀ i : Fin (xs.length+2), w i.val = false)
    (pos : 0 < k) (le : k ≤ r) (μ : Measure Ω)

include room good ideal pos le

theorem dependent_joint (requested : User m → Bool) (E : Set Ω) :
    let A := fun x ↦ (program a b xs n r (which x) watch vote).player q
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧
      GroupEvent a b xs (choice (which ω.1) (D.initial ω.1)).val k requested
        ((D.derived f).game.run (A ω.1) k w ω)} =
      if vote (requested a) then μ.real E * (1/2)^(xs.length+2) else 0 := by
  intro A
  have shape : {ω | ω.1 ∈ E ∧ GroupEvent a b xs (choice (which ω.1) (D.initial ω.1)).val k
      requested ((D.derived f).game.run (A ω.1) k w ω)}
      = {ω | ω.1 ∈ E ∧ vote (requested a) = true ∧
        ∀ i < xs.length+2, ω.2 i 0 = marks a b xs requested i} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (score (which x) watch vote room D f k w x t good ideal pos le requested)
  rw [shape]
  cases vote (requested a) with
  | true =>
    simp only [true_and, ite_true]
    exact first_bits _ _ _ _
  | false => simp

theorem dependent_branch (requested : User m → Bool) (j : Fin (limit+1)) :
    let A := fun x ↦ (program a b xs n r (which x) watch vote).player q
    (law μ (uniform (n+1))).real {ω | choice (which ω.1) (D.initial ω.1) = j ∧
      GroupEvent a b xs j.val k requested ((D.derived f).game.run (A ω.1) k w ω)} =
      if vote (requested a) then μ.real {x | choice (which x) (D.initial x) = j} *
        (1/2)^(xs.length+2) else 0 := by
  intro A
  refine Eq.trans ?_ (dependent_joint which watch vote D f k r w good room ideal pos le μ requested
    {x | choice (which x) (D.initial x) = j})
  apply congrArg (law μ (uniform (n+1))).real
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun eq ↦ by rw [eq]

omit ideal pos le in
theorem dependent_ideal [IsProbabilityMeasure μ] :
    let A := fun x ↦ (program a b xs n r (which x) watch id).player q
    (law μ (uniform (n+1))).real {ω | Game.Accept k true
      ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω)} = Machine.ideal r k := by
  intro A
  unfold Machine.ideal
  by_cases yes : 0 < k ∧ k ≤ r
  · have shape : {ω | Game.Accept k true ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω)}
        = {ω | ω.2 0 0 = true} := by
      ext ⟨x,t⟩
      exact (accepted (which x) watch id room D f k _ x t good (fun _ ↦ rfl) yes.1 yes.2).2.1
    rw [shape,ite_eq_left yes]
    simpa using Adaptive.bit_law (n := n) μ Set.univ true
  · have empty : {ω | Game.Accept k true ((D.derived f).game.run (A ω.1) k (fun _ ↦ false) ω)}
        = ∅ := by
      ext ⟨x,t⟩
      apply iff_false_intro
      intro score
      let j := choice (which x) (D.initial x)
      have bound := (Nat.succ_le_succ (capacity_mono xs.length r j)).trans room
      have eq := (actual (a := a) (b := b) (xs := xs) (which x) watch id D f k
        (fun _ ↦ false) x t q r).1
      have hit := (Machine.accepted_iff j.val (watch j) D f k r (fun _ ↦ false)
        good bound x t).mp ((congrArg (Game.Accept k true) eq).mp score)
      exact yes ⟨hit.1,hit.2.1⟩
    rw [empty,measureReal_empty,ite_eq_right yes]

end Picker
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
