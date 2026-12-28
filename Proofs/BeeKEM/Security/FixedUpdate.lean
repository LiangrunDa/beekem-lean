module

public import Proofs.BeeKEM.Security.ConcurrentPath
public import Proofs.BeeKEM.Security.LiveSingleMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge Position

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q i : Nat}
  (D : Data U Ω P n) {A : Game.Player U (Controller.Reply n (Reply U P))} {k : Nat}
  [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ki_fixed (queries : Game.QueryBound A q)
    (one : ∀ᵐ x ∂μ, ∃ u t, (D.publicInputs x).Single k A u (i+1) t) :
    let ν := finiteLaw μ (uniform n) (i+1)
    let E := single (D.controller.tree A k) (Game.Accept k true) (i+1) i
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |ν.real (E true) - ν.real (E false)| := by
  have large : Game.QueryBound A (q+i+1) := fun r ↦ (queries r).mono (by omega)
  let G := D.controller.tree A k
  let F := Game.Accept (U := U) k true
  have vanish (j : Nat) (ne : j ≠ i) (b : Bool) :
      (law μ (uniform n)).real (event G F j b) = 0 := by
    have first : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
    have null : ∀ᵐ ω ∂law μ (uniform n), ω ∉ event G F j b := by
      refine (first.quasiMeasurePreserving.ae one).mono ?_
      intro ω h
      obtain ⟨u, t, h⟩ := h
      have miss : (G ω.1).probe j ω.2 = none := by
        cases eq : (G ω.1).probe j ω.2 with
        | none => rfl
        | some pair =>
          have val : (G ω.1).value j ω.2 = some pair.1 := by rw [ReadTree.value, eq, Option.map_some]
          obtain ⟨_, hit, _⟩ := D.value_hit ω.1 k A j ω.2 val
          exact (ne (Data.single_hit h hit).1).elim
      simp only [event, Set.mem_ofPred_eq, miss, observe, not_false_eq_true]
    have zero : law μ (uniform n) (event G F j b) = 0 := by simpa [ae_iff] using null
    rw [measureReal_def, zero, ENNReal.toReal_zero]
  rw [D.numbered.ki_sum k μ large]
  dsimp only
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [single_eq _ _ _ _ (Nat.le_succ i) true, single_eq _ _ _ _ (Nat.le_succ i) false]
  · exact fun j _ ne ↦ (congrArg₂ (· - ·) (vanish j ne true) (vanish j ne false)).trans (sub_self _)

end Proofs.BeeKEM.Security.Live.Data
