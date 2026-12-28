module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)
open scoped ENNReal

variable {m q n : Nat} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Trace m) (H : Coord m q → Bool) (k : Nat)

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem two {i j : Fin n} (ne : i ≠ j) :
    MeasurePreserving (fun ω : Fin n → Ω ↦ (ω i,ω j))
      (Measure.pi fun _ : Fin n ↦ μ) (μ.prod μ) := by
  let p := fun x ↦ x = i
  let _ : Fintype (Subtype p) := Subtype.fintype p
  let _ : Fintype {x // ¬p x} := Subtype.fintype (fun x ↦ ¬p x)
  have left := measurePreserving_eval (fun _ : Subtype p ↦ μ) ⟨i,rfl⟩
  have right := measurePreserving_eval (fun _ : {x // ¬p x} ↦ μ) ⟨j,ne.symm⟩
  exact (left.prod right).comp (measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n ↦ μ) (· = i))

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem union_le {ν : Measure Ω} [IsFiniteMeasure ν] {p : ℝ} (E : Fin n → Set Ω)
    (le : ∀ i, ν.real (E i) ≤ p) :
    ν.real (⋃ i, E i) ≤ n * p := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ le i)

def factor (t : Nat) := t + t*t

theorem factor_poly {t : Nat → Nat} (pt : PolyBound t) :
    PolyBound (fun z ↦ factor (t z)) := pt.add (pt.mul pt)

theorem batch (t : Nat) {B M : Nat} (up : B+B ≤ M) :
    (Measure.pi fun _ : Fin t ↦ μ).real {ω | pass q k M (X ∘ ω) = false} ≤
      factor t * penalty μ X H k B := by
  let ν := Measure.pi fun _ : Fin t ↦ μ
  let E := fun i : Fin t ↦ {ω : Fin t → Ω | avoid μ X H k (X (ω i)) B}
  let D := fun i j : Fin t ↦ {ω : Fin t → Ω | i ≠ j ∧ outside H k (X (ω i)) (X (ω j)) = true}
  have one (i : Fin t) : ν.real (E i) ≤ single μ X H k B := by
    let s := {u | avoid μ X H k (X u) B}
    exact (measurePreserving_eval (fun _ ↦ μ) i).measureReal_preimage
      (Set.to_countable s).measurableSet.nullMeasurableSet |>.le
  have both (i j : Fin t) : ν.real (D i j) ≤ pair μ X H k := by
    by_cases h : i = j
    · subst j
      simp only [D,ne_eq,not_true_eq_false,false_and,Set.ofPred_false,measureReal_empty]
      exact measureReal_nonneg
    let s := {p : Ω × Ω | outside H k (X p.1) (X p.2) = true}
    exact (measureReal_mono (show D i j ⊆ (fun ω : Fin t → Ω ↦ (ω i,ω j)) ⁻¹' s from
      fun _ mem ↦ mem.2)).trans_eq ((two μ h).measureReal_preimage
        (Set.to_countable s).measurableSet.nullMeasurableSet)
  have le : {ω : Fin t → Ω | pass q k M (X ∘ ω) = false} ⊆
      (⋃ i, E i) ∪ ⋃ i, ⋃ j, D i j := by
    intro ω bad
    by_contra no
    have valid (i) : ¬avoid μ X H k ((X ∘ ω) i) B :=
      fun e ↦ no (Or.inl (Set.mem_iUnion.mpr ⟨i,e⟩))
    have inside (i j) (ne : i ≠ j) : outside H k ((X ∘ ω) i) ((X ∘ ω) j) = false :=
      Bool.eq_false_iff.mpr fun e ↦ no (Or.inr
        (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,ne,e⟩⟩))
    have clear : Clear q k (Set.range (X ∘ ω)) := by
      rintro x ⟨i,rfl⟩
      exact Bool.eq_true_of_not_eq_false fun e ↦ valid i (Or.inl e)
    exact Bool.noConfusion (bad.symm.trans (pass_iff.mpr ⟨clear,
      (width_bound μ X H k valid inside).trans up⟩))
  refine (measureReal_mono le).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add (union_le E one)
    (union_le (fun i ↦ ⋃ j, D i j) (fun i ↦ union_le (D i) (both i)))).trans ?_
  unfold factor penalty
  rw [Nat.cast_add,Nat.cast_mul]
  have a : 0 ≤ single μ X H k B := measureReal_nonneg
  have b : 0 ≤ pair μ X H k := measureReal_nonneg
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) b,
    mul_nonneg (mul_self_nonneg (t:ℝ)) a]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
