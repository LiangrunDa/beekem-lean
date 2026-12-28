module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCount
public import Proofs.BeeKEM.Security.LiveAgreementBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

namespace Setup

variable {P : Nat → Suite} {bits : Nat → Nat} (A : Setup P bits)

noncomputable def worst (z : Nat) : ℝ≥0∞ :=
  (A.failures z : ℝ≥0∞) / 2 ^ ((A.pairs z).length + (A.coins z).length)

theorem worst_eq (z : Nat) : A.worst z = 2 ^ bits z * A.error z := by
  rw [worst,A.fraction,inputBits,show (A.pairs z).length + (bits z + (A.coins z).length) =
    bits z + ((A.pairs z).length + (A.coins z).length) from by omega,pow_add (2 : ℝ≥0∞) (bits z)]
  rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
  have cancel : (2 : ℝ≥0∞) ^ bits z * (2 ^ bits z)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  calc
    _ = ((2 : ℝ≥0∞) ^ bits z * (2 ^ bits z)⁻¹) * ((A.failures z : ℝ≥0∞) *
        (2 ^ ((A.pairs z).length + (A.coins z).length))⁻¹) := by rw [cancel,one_mul]
    _ = _ := by ac_rfl

theorem error_zero (z : Nat) (perfect : ∀ x, A.failure z x = false) : A.error z = 0 := by
  simp [error,perfect]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem actual_le_worst (z : Nat) : RoundTrip.actualError (A.S z) ≤ A.worst z := by
  let T := A.S z
  have : Countable (P z).SK := (A.e z).injective.countable
  let Y : Set (Batch.Pair (P z) × (P z).Coins) :=
    {p | ∃ d, (d,p.2) ∈ badInputs (P z) p.1.2}
  have drop : MeasurePreserving (fun u ↦ (u.1,u.2.2))
      (T.pairs.prod ((T.pairs.prod (T.pairs.map Prod.fst)).prod T.coins))
      (T.pairs.prod T.coins) := by
    have : IsProbabilityMeasure (T.pairs.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    exact (MeasurePreserving.id T.pairs).prod measurePreserving_snd
  have le : RoundTrip.actualError T ≤ T.pairs.prod T.coins Y := by
    rw [← drop.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact measure_mono fun _ h ↦ ⟨_,h⟩
  let F := (exact_distribution (A.pairs z)).prod (exact_distribution (A.coins z))
  let μ := (uniform (A.pairs z).length).prod (uniform (A.coins z).length)
  let bad := Finset.univ.filter fun x : A.Seeds z ↦ A.failure z x = true
  let packet := fun x : A.Seeds z ↦ ({(x.1,x.2.2)} : Set (Bits (A.pairs z).length × Bits (A.coins z).length))
  have one (x : A.Seeds z) : μ (packet x) =
      1 / 2 ^ ((A.pairs z).length + (A.coins z).length) := by
    rw [show packet x = {x.1} ×ˢ {x.2.2} from Set.singleton_prod_singleton.symm,
      show μ = _ from rfl,Measure.prod_prod,uniform_singleton,uniform_singleton]
    simp only [one_div,pow_add]
    rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
  apply le.trans
  change (distribution (A.pairs z)).prod (distribution (A.coins z)) Y ≤ _
  rw [← F.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le bad packet (μ := μ)).trans ?_)
  · rintro ⟨u,v⟩ ⟨d,err⟩
    let x : A.Seeds z := (u,A.key z d,v)
    have problem : A.failure z x = true := by
      rw [failure_iff]
      dsimp [x]
      rw [Equiv.symm_apply_apply]
      exact err
    exact Set.mem_iUnion₂.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,problem⟩,rfl⟩
  simp only [one, Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  exact le_rfl

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
