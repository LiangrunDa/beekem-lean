module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactAudit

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

abbrev Rounds (Ω : Type) (n : Nat) := Fin n → Ω × Ω

def scan (q k : Nat) (v : Rounds (Trace m) n) (c : Coord m q) : Bool :=
  (List.finRange n).any fun i ↦ clash (observation m q) k (v i).1 (v i).2 c

def marks (q k : Nat) (x : Rounds Ω n) : Coord m q → Bool :=
  scan q k (fun i ↦ (X (x i).1,X (x i).2))

omit [MeasurableSpace Ω] in
theorem marks_iff (x : Rounds Ω n) (c : Coord m q) :
    marks X q k x c = true ↔
      ∃ i, clash (observation m q) k (X (x i).1) (X (x i).2) c = true := by
  simp [marks,scan]

noncomputable def pairs (n : Nat) := Measure.pi (fun _ : Fin n ↦ μ.prod μ)

noncomputable def exam (C : Nat) := μ.prod (Measure.pi fun _ : Fin C ↦ μ)

def failed (q k n C : Nat) : Set (Rounds Ω n × Ω × (Fin C → Ω)) :=
  {v | v.2 ∈ none X (marks X q k v.1) k C}

noncomputable def tryout (q k n C : Nat) :=
  ((pairs μ n).prod (exam μ C)).real (failed X q k n C)

def exposed (q k n : Nat) : Set (Rounds Ω n × Ω × Ω) :=
  {v | outside (marks X q k v.1) k (X v.2.1) (X v.2.2) = true}

noncomputable def novelty (q k n : Nat) :=
  ((pairs μ n).prod (μ.prod μ)).real (exposed X q k n)

variable [IsProbabilityMeasure μ]

instance (n : Nat) : IsProbabilityMeasure (pairs μ n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ μ.prod μ))

instance (C : Nat) : IsProbabilityMeasure (exam μ C) :=
  inferInstanceAs (IsProbabilityMeasure (μ.prod (Measure.pi fun _ : Fin C ↦ μ)))

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem tryout_le (n C : Nat) :
    tryout μ X q k n C ≤ attempts μ X H k C + n * pair μ X H k := by
  let E := {p : Ω × Ω | outside H k (X p.1) (X p.2) = true}
  let D := fun i : Fin n ↦ {x : Rounds Ω n | x i ∈ E}
  have bad : (pairs μ n).real (⋃ i, D i) ≤ n * pair μ X H k := by
    apply union_le
    intro i
    exact (measurePreserving_eval (fun _ ↦ μ.prod μ) i).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet |>.le
  have sub : failed X q k n C ⊆
      (Set.univ ×ˢ none X H k C) ∪ ((⋃ i, D i) ×ˢ Set.univ) := by
    rintro ⟨x,u,v⟩ fail
    by_cases h : x ∈ ⋃ i, D i
    · exact Or.inr ⟨h,trivial⟩
    have incl (c) (hc : marks X q k x c = true) : H c = true := by
      obtain ⟨i,ok⟩ := (marks_iff X k x c).mp hc
      exact Bool.eq_true_of_not_eq_false fun low ↦ h (Set.mem_iUnion.mpr
        ⟨i,(outside_iff H k _ _).mpr ⟨c,low,ok⟩⟩)
    refine Or.inl ⟨trivial,?_⟩
    rcases fail with no|miss
    · exact Or.inl no
    refine Or.inr fun i ↦ Bool.eq_false_iff.mpr fun good ↦ ?_
    have flip (b) (yes : equal H k b (X u) (X (v i)) = true) :
        equal (marks X q k x) k b (X u) (X (v i)) = true :=
      (equal_iff _ _ _ _ _).mpr fun c hc ↦ (equal_iff _ _ _ _ _).mp yes c (incl c hc)
    exact Bool.noConfusion ((miss i).symm.trans ((Bool.or_eq_true ..).mpr
      (((Bool.or_eq_true ..).mp good).imp (flip false) (flip true))))
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
  exact add_le_add le_rfl bad

theorem first_time {p : ℝ} (n : Nat) (nn : 0 ≤ p) (le : p ≤ 1) :
    (1-p)^n * p ≤ 1 / ((n:ℝ)+1) := by
  have h : ((n:ℝ)+1) * p ≤ (1+p)^n :=
    le_trans (by linarith : ((n:ℝ)+1) * p ≤ 1+n*p) (one_add_mul_le_pow (by linarith) _)
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm p]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr le) n)).trans
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg (sub_nonneg.mpr le) (by positivity))
  nlinarith [sq_nonneg p]

theorem novelty_le (q n : Nat) :
    novelty μ X q k n ≤ (m+1+(q+1) : Nat) * (1 / ((n:ℝ)+1)) := by
  let E := fun c : Coord m q ↦ {p : Ω × Ω |
    clash (observation m q) k (X p.1) (X p.2) c = true}
  let D := fun c ↦ (Set.univ.pi fun _ : Fin n ↦ (E c)ᶜ) ×ˢ E c
  have sub : exposed X q k n ⊆ ⋃ c, D c := by
    rintro ⟨x,u,v⟩ hy
    obtain ⟨c,off,cl⟩ := (outside_iff _ _ _ _).mp hy
    refine Set.mem_iUnion.mpr ⟨c,?_,cl⟩
    intro i _ h
    exact Bool.noConfusion (off.symm.trans ((marks_iff X k x c).mpr ⟨i,h⟩))
  have one (c : Coord m q) :
      ((pairs μ n).prod (μ.prod μ)).real (D c) ≤ 1 / ((n:ℝ)+1) := by
    dsimp only [D]
    rw [measureReal_prod_prod]
    have eq : (pairs μ n).real (Set.univ.pi fun _ : Fin n ↦ (E c)ᶜ) =
        (1 - (μ.prod μ).real (E c))^n := by
      rw [← probReal_compl_eq_one_sub (Set.to_countable (E c)).measurableSet]
      simp only [pairs,measureReal_def,Measure.pi_pi,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [eq]
    exact first_time n measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ one c)).trans
  simp [nsmul_eq_mul,Coord,User]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
