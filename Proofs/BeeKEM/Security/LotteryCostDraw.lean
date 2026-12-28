module

public import Proofs.BeeKEM.Security.LotteryCostSeed
public import Proofs.BeeKEM.Security.SelectCostActorPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.AddressSampler

open MeasureTheory IdealSecret
open Cost (Tick)

variable {Q w h : Nat}

def rank (w : Nat) : Bits w ≃ Fin (2^w) :=
  (Equiv.arrowCongr (Equiv.refl (Fin w)) finTwoEquiv.symm).trans finFunctionFinEquiv

def digits (a : Bits w) : List Nat :=
  List.ofFn fun i ↦ (finTwoEquiv.symm (a i)).val * 2 ^ i.val

theorem digits_sum (a : Bits w) : (digits a).sum = (rank w a).val := by
  rw [digits, List.sum_ofFn]
  rfl

def encode (a : Bits w) : Tick (Fin (2^w)) :=
  let xs := digits a
  ⟨⟨xs.sum, by rw [show xs.sum = (rank w a).val from digits_sum a]; exact (rank w a).isLt⟩,
    8 * xs.length + 2⟩

theorem encode_value (a : Bits w) : (encode a).value = rank w a :=
  Fin.ext (digits_sum a)

theorem encode_steps (a : Bits w) : (encode a).steps = 8*w+2 := by simp [encode, digits]

abbrev Choices (Q w h : Nat) := ((Fin Q × Bits w) × Fin Q) × Fin (2*h)

def squeeze (Q w h : Nat) : Choices Q w h ≃ Fin (Q*2^w*Q) × Fin (2*h) :=
  let left := ((Equiv.refl (Fin Q)).prodCongr (rank w)).trans finProdFinEquiv
  ((left.prodCongr (Equiv.refl (Fin Q))).trans finProdFinEquiv).prodCongr (Equiv.refl _)

def sample (x : Choices Q w h) : Tick (Nat × Nat) :=
  let r := encode x.1.1.2
  let a := finProdFinEquiv (x.1.1.1, r.value)
  let b := finProdFinEquiv (a, x.1.2)
  ⟨(b.val, x.2.val), r.steps + 14⟩

theorem sample_value (x : Choices Q w h) :
    (sample x).value = Prod.map Fin.val Fin.val (squeeze Q w h x) := by
  simp only [sample, encode_value]
  rfl

theorem sample_steps (x : Choices Q w h) : (sample x).steps = 8*w+16 := by
  simp only [sample, encode_steps, Nat.add_assoc]

theorem sample_poly {w : Nat → Nat} (pw : PolyBound w) :
    PolyBound (fun z ↦ 8*w z+16) :=
  ((PolyBound.const 8).mul pw).add (PolyBound.const 16)

section Law

noncomputable def finite (α : Type) [Fintype α] [MeasurableSpace α] : Measure α :=
  Measure.uniformOfFinset Finset.univ

variable {α β : Type} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]

instance finite_finite : IsFiniteMeasure (finite α) := by
  constructor
  by_cases e : Fintype.card α = 0
  · simp [finite, Measure.uniformOfFinset_apply, e]
  · rw [finite, Measure.uniformOfFinset_apply]
    exact ENNReal.div_lt_top (by finiteness) (by simp [e])

theorem finite_prod : (finite α).prod (finite β) = finite (α × β) := by
  refine Measure.ext_of_singleton fun ⟨a,b⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp [finite, ENNReal.mul_inv]

theorem finite_preserving (e : α ≃ β) :
    MeasurePreserving e (finite α) (finite β) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have pre : e ⁻¹' {b} = {e.symm b} := by
    ext a
    exact e.eq_symm_apply.symm
  rw [pre]
  simp [finite, Fintype.card_congr e]

end Law

theorem finite_draw (hq : 0 < Q) (hh : 0 < h) :
    MeasurePreserving (Prod.map Fin.val Fin.val)
      (finite (Fin Q × Fin (2*h))) (Averaging.draw Q h) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun ⟨i,j⟩ ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Averaging.draw, Averaging.sites, ite_eq_right (by omega)]
  by_cases hi : i < Q ∧ j < 2*h
  · have pre : (Prod.map Fin.val Fin.val : Fin Q × Fin (2*h) → Nat × Nat) ⁻¹' {(i,j)} =
        {(⟨i, hi.1⟩, ⟨j, hi.2⟩)} := by
      ext ⟨a,b⟩
      simp [Fin.ext_iff]
    rw [pre]
    simp [finite, hi.1, hi.2]
  · have pre : (Prod.map Fin.val Fin.val : Fin Q × Fin (2*h) → Nat × Nat) ⁻¹' {(i,j)} =
        ∅ := by
      ext ⟨a,b⟩
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl,rfl⟩
      exact hi ⟨a.isLt,b.isLt⟩
    rw [pre, measure_empty, Measure.uniformOfFinset_apply_singleton_of_notMem]
    simpa only [Finset.mem_product, Finset.mem_range] using hi

noncomputable def choices (Q w h : Nat) : Measure (Choices Q w h) :=
  (((finite (Fin Q)).prod (uniform w)).prod (finite (Fin Q))).prod (finite (Fin (2*h)))

theorem choices_eq : choices Q w h = finite (Choices Q w h) := by
  change (((finite (Fin Q)).prod (finite (Bits w))).prod
    (finite (Fin Q))).prod (finite (Fin (2*h))) = _
  rw [finite_prod, finite_prod, finite_prod]

theorem sample_law (hq : 0 < Q) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (sample x).value)
      (choices Q w h) (Averaging.draw (Q*2^w*Q) h) := by
  rw [choices_eq]
  simp_rw [sample_value]
  exact (finite_draw (by positivity : 0 < Q*2^w*Q) hh).comp
    (finite_preserving (squeeze Q w h))

theorem sample_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (hq : 0 < Q) (hh : 0 < h) {f : (Nat × Nat) × Ω → Bool}
    (meas : Measurable f) :
    ((choices Q w h).prod μ).real {x | f ((sample x.1).value, x.2) = true} =
      ((Averaging.draw (Q*2^w*Q) h).prod μ).real {x | f x = true} := by
  have : SFinite (choices Q w h) := by rw [choices_eq]; infer_instance
  exact ((sample_law hq hh).prod (MeasurePreserving.id μ)).measureReal_preimage
    (meas (measurableSet_singleton true)).nullMeasurableSet

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.AddressSampler
