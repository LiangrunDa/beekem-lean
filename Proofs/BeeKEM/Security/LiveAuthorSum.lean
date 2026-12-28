module

public import Proofs.BeeKEM.Security.LiveAuthorLaw
public import Proofs.BeeKEM.Security.LiveSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open MeasureTheory IdealSecret SingleChallenge

variable {Ω : Type} {P : Suite} {n q : Nat}

namespace Data

variable {U : Type} [DecidableEq U] (D : Data U Ω P n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)

theorem authorEvent_empty {i : Nat} {u : U}
    (miss : ∀ x t, D.targetAuthor A k i x t ≠ some u) (b : Bool) :
    D.authorEvent A k i u b = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x yes ↦ miss x.1 x.2 yes.1

variable [Fintype U] [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem ki_author_range (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |∑ i ∈ Finset.range q, ∑ u : U,
        ((law μ (uniform n)).real (D.authorEvent A k i u true) -
          (law μ (uniform n)).real (D.authorEvent A k i u false))| := by
  rw [D.numbered.ki_sum k μ queries]
  apply congrArg abs
  apply Finset.sum_congr rfl
  intro i _
  rw [D.event_sum, D.event_sum, Finset.sum_sub_distrib]

theorem ki_author_sum (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |∑ i : Fin q, ∑ u : U,
        ((law μ (uniform n)).real (D.authorEvent A k i.val u true) -
          (law μ (uniform n)).real (D.authorEvent A k i.val u false))| := by
  rw [D.ki_author_range A k μ queries]
  rw [← Fin.sum_univ_eq_sum_range]

theorem ki_le_author_sum (queries : Game.QueryBound A q) :
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      ∑ i : Fin q, ∑ u : U,
        |(law μ (uniform n)).real (D.authorEvent A k i.val u true) -
          (law μ (uniform n)).real (D.authorEvent A k i.val u false)| := by
  rw [D.ki_author_sum A k μ queries]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)

end Data

namespace Series

variable (D : Data Bool Ω P n) (k : Nat) {tail : Fork.Tail P n}

theorem author_zero (ok : Policy tail) (u b : Bool) :
    D.authorEvent (player tail) k 0 u b = ∅ := by
  apply D.authorEvent_empty
  intro x t h
  obtain ⟨p, hit, _, order, _⟩ := D.targetAuthor_spec _ _ h
  have lower : 2 ≤ p.op := (Data.multi_hit (real_multi D x k ok) hit).2.1
  omega

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem ki_author_sum (ok : Policy tail) (queries : Game.QueryBound (player tail) q) :
    D.controller.source.game.ki (law μ (uniform n)) (player tail) k =
      |∑ i ∈ Finset.Ico 1 q, ∑ u : Bool,
        ((law μ (uniform n)).real (D.authorEvent (player tail) k i u true) -
          (law μ (uniform n)).real (D.authorEvent (player tail) k i u false))| := by
  rw [D.ki_author_range _ k μ queries]
  apply congrArg abs
  symm
  apply Finset.sum_subset (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
  intro i hi absent
  have eq : i = 0 := by
    simp only [Finset.mem_Ico, Finset.mem_range] at hi absent
    omega
  subst i
  simp [author_zero D k ok]

theorem ki_le_author_sum (ok : Policy tail) (queries : Game.QueryBound (player tail) q) :
    D.controller.source.game.ki (law μ (uniform n)) (player tail) k ≤
      ∑ i ∈ Finset.Ico 1 q, ∑ u : Bool,
        |(law μ (uniform n)).real (D.authorEvent (player tail) k i u true) -
          (law μ (uniform n)).real (D.authorEvent (player tail) k i u false)| := by
  rw [ki_author_sum D k μ ok queries]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)

end Series
end Proofs.BeeKEM.Security.Live
