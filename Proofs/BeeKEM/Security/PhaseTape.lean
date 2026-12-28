module

public import Proofs.BeeKEM.Security.PositionFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge FreshTape Finset
open scoped ENNReal

variable {Ω K : Type} {lo n : Nat}

def cat (p : Fin lo → K) (t : Nat → K) (j : Nat) :=
  if h : j < lo then p ⟨j,h⟩ else t (j-lo)

theorem cat_before (p : Fin lo → K) (t : Nat → K) (j : Fin lo) :
    cat p t j.val = p j := by simp [cat,j.isLt]

theorem cat_after (p : Fin lo → K) (t : Nat → K) (j : Nat) :
    cat p t (j+lo) = t j := by simp [cat]

def attach (p : Fin lo → K) (ω : Coins Ω K) : Coins Ω K := (ω.1,cat p ω.2)

variable [MeasurableSpace Ω] [MeasurableSpace K]

theorem measurable_cat (lo : Nat) :
    Measurable (fun z : (Fin lo → K) × (Nat → K) ↦ cat z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < lo
  · simp only [cat,dite_eq_left hj]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [cat,dite_eq_right hj]
  exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_attach (p : Fin lo → K) : Measurable (attach (Ω := Ω) p) :=
  measurable_fst.prodMk ((measurable_cat lo).comp (measurable_const.prodMk measurable_snd))

variable (ν : Measure K) [IsProbabilityMeasure ν]

noncomputable abbrev block (ν : Measure K) (lo : Nat) := Measure.pi fun _ : Fin lo ↦ ν

private noncomputable def front (lo : Nat) (s : Finset Nat) : Finset (Fin lo) :=
  s.preimage Fin.val Fin.val_injective.injOn

private noncomputable def back (lo : Nat) (s : Finset Nat) : Finset Nat :=
  s.preimage (· + lo) (fun _ _ _ _ eq ↦ Nat.add_right_cancel eq)

private theorem mem_front {s : Finset Nat} {i : Fin lo} :
    i ∈ front lo s ↔ i.val ∈ s := Finset.mem_preimage (f := Fin.val)

private theorem mem_back {s : Finset Nat} {i : Nat} :
    i ∈ back lo s ↔ i+lo ∈ s := Finset.mem_preimage (f := (· + lo))

private theorem split_prod (lo : Nat) (s : Finset Nat) (g : Nat → ℝ≥0∞) :
    (∏ i ∈ front lo s, g i.val) * (∏ i ∈ back lo s, g (i+lo)) = ∏ i ∈ s, g i := by
  rw [← prod_filter_mul_prod_filter_not s (· < lo) g]
  congr 1
  · refine prod_bij (fun i _ ↦ i.val) (fun i hi ↦ mem_filter.mpr ⟨mem_front.mp hi,i.isLt⟩)
      (fun _ _ _ _ eq ↦ Fin.ext eq) ?_ (fun _ _ ↦ rfl)
    intro i hi
    exact ⟨⟨i,(mem_filter.mp hi).2⟩,mem_front.mpr (mem_filter.mp hi).1,rfl⟩
  refine prod_bij (fun i _ ↦ i+lo) (fun i hi ↦ mem_filter.mpr ⟨mem_back.mp hi,by omega⟩)
    (fun _ _ _ _ eq ↦ Nat.add_right_cancel eq) ?_ (fun _ _ ↦ rfl)
  intro i hi
  obtain ⟨mem,le⟩ := mem_filter.mp hi
  have eq : i-lo+lo = i := Nat.sub_add_cancel (Nat.le_of_not_gt le)
  exact ⟨i-lo,mem_back.mpr (eq.symm ▸ mem),eq⟩

theorem cat_preserving (lo : Nat) :
    MeasurePreserving (fun z : (Fin lo → K) × (Nat → K) ↦ cat z.1 z.2)
      ((block ν lo).prod (series ν)) (series ν) := by
  refine ⟨measurable_cat lo, Measure.eq_infinitePi _ ?_⟩
  intro s E hE
  have split : (fun z : (Fin lo → K) × (Nat → K) ↦ cat z.1 z.2) ⁻¹'
      Set.pi (↑s : Set Nat) E =
      (Set.pi (↑(front lo s) : Set (Fin lo)) (fun i ↦ E i.val)) ×ˢ
      Set.pi (↑(back lo s) : Set Nat) (fun i ↦ E (i+lo)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe,
      mem_front, mem_back]
    constructor
    · intro h
      exact ⟨fun i hi ↦ by rw [← cat_before z.1 z.2 i]; exact h _ hi,
        fun i hi ↦ by rw [← cat_after z.1 z.2 i]; exact h _ hi⟩
    rintro ⟨p,t⟩ i hi
    by_cases h : i < lo
    · rw [cat,dite_eq_left h]; exact p ⟨i,h⟩ hi
    rw [cat,dite_eq_right h]
    have eq := Nat.sub_add_cancel (Nat.le_of_not_gt h)
    have hy := t (i-lo) (eq.symm ▸ hi)
    rw [eq] at hy
    exact hy
  rw [Measure.map_apply (measurable_cat lo) (.pi s.countable_toSet hE),split,
    Measure.prod_prod,block,← Measure.infinitePi_eq_pi,series,
    Measure.infinitePi_pi _ (s := front lo s) (t := fun i ↦ E i.val)
      (fun i hi ↦ hE _ (mem_front.mp hi)),
    Measure.infinitePi_pi _ (s := back lo s) (t := fun i ↦ E (i+lo))
      (fun i hi ↦ hE _ (mem_back.mp hi))]
  exact split_prod lo s (fun i ↦ ν (E i))

theorem law_preserving (μ : Measure Ω) [SFinite μ] (ν : Measure K)
    [IsProbabilityMeasure ν] (lo : Nat) :
    MeasurePreserving (fun z : (Fin lo → K) × Coins Ω K ↦ attach z.1 z.2)
      ((block ν lo).prod (law μ ν)) (law μ ν) := by
  have flip := Measure.measurePreserving_swap (μ := block ν lo) (ν := μ)
  have shift := ((measurePreserving_prodAssoc μ (block ν lo) (series ν)).comp
    (flip.prod (MeasurePreserving.id (series ν)))).comp
      ((measurePreserving_prodAssoc (block ν lo) μ (series ν)).symm _)
  exact ((MeasurePreserving.id μ).prod (cat_preserving ν lo)).comp shift

section Average

variable (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure K)
    [IsProbabilityMeasure ν] [Fintype K] [MeasurableSingletonClass K]

theorem split_real (lo : Nat) {E : Set (Coins Ω K)} (h : MeasurableSet E) :
    (law μ ν).real E =
      ∑ p : Fin lo → K, (law μ ν).real (attach p ⁻¹' E) * (block ν lo).real {p} := by
  have : IsFiniteMeasure (law μ ν) := by unfold law; infer_instance
  have mp := law_preserving μ ν lo
  rw [← mp.measureReal_preimage h.nullMeasurableSet,measureReal_def,
    Measure.prod_apply (mp.measurable h),lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [ENNReal.toReal_mul]
  rfl

theorem fixed_prefix [Nonempty K] (lo : Nat) {E₀ E₁ : Set (Coins Ω K)}
    (h₀ : MeasurableSet E₀) (h₁ : MeasurableSet E₁) :
    ∃ p : Fin lo → K, |(law μ ν).real E₀ - (law μ ν).real E₁| ≤
      |(law μ ν).real (attach p ⁻¹' E₀) - (law μ ν).real (attach p ⁻¹' E₁)| := by
  let diff (p : Fin lo → K) :=
    (law μ ν).real (attach p ⁻¹' E₀) - (law μ ν).real (attach p ⁻¹' E₁)
  obtain ⟨p,_,top⟩ := exists_max_image univ (fun p ↦ |diff p|) univ_nonempty
  refine ⟨p,?_⟩
  rw [split_real μ ν lo h₀,split_real μ ν lo h₁,← sum_sub_distrib]
  simp only [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ x, |diff p| * (block ν lo).real {x})
  · apply sum_le_sum
    intro x hx
    rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_right (top x hx) measureReal_nonneg
  rw [← mul_sum,sum_measureReal_singleton,coe_univ,measureReal_def,
    measure_univ,ENNReal.toReal_one,mul_one]

theorem exists_prefix (n lo : Nat) {E₀ E₁ : Set (Coins Ω (Bits n))}
    (h₀ : MeasurableSet E₀) (h₁ : MeasurableSet E₁) :
    ∃ p : Fin lo → Bits n,
      |(law μ (uniform n)).real E₀ - (law μ (uniform n)).real E₁| ≤
      |(law μ (uniform n)).real (attach p ⁻¹' E₀) -
        (law μ (uniform n)).real (attach p ⁻¹' E₁)| :=
  fixed_prefix μ (uniform n) lo h₀ h₁

end Average

end Proofs.BeeKEM.Security.Live.Phase
