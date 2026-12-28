module

public import Proofs.BeeKEM.Security.FixedReplay
public import Proofs.BeeKEM.Security.LiveMultiMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge Finset

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q : Nat}
    (D : Data U Ω P n) {A : Game.Player U (Controller.Reply n (Reply U P))} {k : Nat}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def contribution (μ : Measure Ω)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k i : Nat) (b : Bool) : ℝ :=
  (law μ (uniform n)).real (Position.event (D.controller.tree A k) (Game.Accept k true) i b)

theorem ki_on (queries : Game.QueryBound A q) (s : Finset Nat)
    (support : ∀ᵐ x ∂μ, ∀ i t p, D.targetRoot x k A i t = some p → i ∈ s) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |∑ i ∈ s, Batch.Path.diff (D.contribution μ A k i)| := by
  let N := q + s.sup id + 1
  have large : Game.QueryBound A N := fun r ↦ (queries r).mono (by unfold N; omega)
  have sub : s ⊆ range N := by
    intro i hi
    have le : i ≤ s.sup id := le_sup (f := id) hi
    apply mem_range.mpr
    unfold N
    omega
  have vanish (j : Nat) (ne : j ∉ s) (b : Bool) : D.contribution μ A k j b = 0 := by
    have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
    let E := Position.event (D.controller.tree A k) (Game.Accept k true) j b
    have null : ∀ᵐ ω ∂law μ (uniform n), ω ∉ E := by
      refine (fst.quasiMeasurePreserving.ae support).mono ?_
      intro ω h
      have miss : (D.controller.tree A k ω.1).probe j ω.2 = none := by
        cases eq : (D.controller.tree A k ω.1).probe j ω.2 with
        | none => rfl
        | some pair =>
          have val : (D.controller.tree A k ω.1).value j ω.2 = some pair.1 := by
            rw [ReadTree.value, eq, Option.map_some]
          obtain ⟨p, hit, _⟩ := D.value_hit ω.1 k A j ω.2 val
          exact (ne (h j ω.2 p hit)).elim
      simp only [E, Position.event, Set.mem_ofPred_eq, miss, Position.observe, not_false_eq_true]
    have zero : law μ (uniform n) E = 0 := by simpa [ae_iff] using null
    exact congrArg ENNReal.toReal zero |>.trans ENNReal.toReal_zero
  rw [D.numbered.ki_sum k μ large]
  apply congrArg abs
  symm
  apply Finset.sum_subset sub
  intro j _ ne
  rw [Batch.Path.diff, vanish j ne true, vanish j ne false, sub_self]

theorem ki_roots (queries : Game.QueryBound A q) (s : Finset Nat)
    (many : ∀ᵐ x ∂μ, ∃ roots, (D.publicInputs x).Multi k A roots ∧
      ∀ p, roots p → p.op - 1 ∈ s) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |∑ i ∈ s, Batch.Path.diff (D.contribution μ A k i)| := by
  apply D.ki_on queries
  refine many.mono fun _ hs _ _ p hit ↦ ?_
  obtain ⟨_, valid, covered⟩ := hs
  obtain ⟨e, hv⟩ := Data.multi_hit valid hit
  exact e ▸ covered p hv

end Proofs.BeeKEM.Security.Live.Data
