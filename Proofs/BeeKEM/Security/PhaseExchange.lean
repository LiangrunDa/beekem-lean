module

public import Proofs.BeeKEM.Security.PhaseIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge Finset

variable {K Ω : Type} {M lo n : Nat}

def overwrite (r : Fin M → K) (p : Fin lo → K) (j : Fin M) : K :=
  if h : j.val < lo then p ⟨j.val,h⟩ else r j

theorem truncate_overwrite (h : lo ≤ M) (r : Fin M → K) (p : Fin lo → K) :
    truncate h (overwrite r p) = p := by
  funext i
  simp [truncate,overwrite,i.isLt]

theorem overwrite_twice (h : lo ≤ M) (r : Fin M → K) (p : Fin lo → K) :
    overwrite (overwrite r p) (truncate h r) = r := by
  funext i
  by_cases hi : i.val < lo <;> simp [truncate,overwrite,hi]

def exchange (h : lo ≤ M) (K : Type) :
    ((Fin M → K) × (Fin lo → K)) ≃ ((Fin M → K) × (Fin lo → K)) :=
  Function.Involutive.toPerm (fun x ↦ (overwrite x.1 x.2,truncate h x.1)) (by
    intro x
    exact Prod.ext (overwrite_twice h _ _) (truncate_overwrite h _ _))

theorem block_exchange (h : lo ≤ M) (f : (Fin M → Bits n) → (Fin lo → Bits n) → ℝ) :
    (∫ r, ∫ p, f (overwrite r p) (truncate h r) ∂block (uniform n) lo ∂block (uniform n) M) =
      ∫ r, ∫ p, f r p ∂block (uniform n) lo ∂block (uniform n) M := by
  simp only [integral_block, ← sum_div]
  exact congrArg (fun x : ℝ ↦ x / 2^(n*lo) / 2^(n*M)) (by
    simpa only [Fintype.sum_prod_type] using!
      Equiv.sum_comp (exchange h (Bits n)) (fun z ↦ f z.1 z.2))

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def seedWithPrefix (lo : Nat) (r : Fin M → K) (ω : Coins Ω K) : Fin M → K :=
  overwrite r (fun i : Fin lo ↦ ω.2 i.val)

omit [MeasurableSpace Ω] in
theorem seedWithPrefix_attach (r : Fin M → K) (p : Fin lo → K) (ω : Coins Ω K) :
    seedWithPrefix lo r (attach p ω) = overwrite r p :=
  congrArg (overwrite r) (funext fun i ↦ cat_before p ω.2 i)

theorem measurable_seedWithPrefix (lo : Nat) (r : Fin M → Bits n) :
    Measurable (seedWithPrefix (Ω := Ω) lo r) :=
  (measurable_of_countable (overwrite (lo := lo) r)).comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)

variable (E : (Fin M → Bits n) → Set (Coins Ω (Bits n)))

def rerun (lo : Nat) (r : Fin M → Bits n) : Set (Coins Ω (Bits n)) :=
  {ω | ω ∈ E (seedWithPrefix lo r ω)}

theorem measurable_rerun (lo : Nat) (r : Fin M → Bits n) (meas : ∀ x, MeasurableSet (E x)) :
    MeasurableSet (rerun E lo r) := by
  let G : Set ((Fin M → Bits n) × Coins Ω (Bits n)) := {w | w.2 ∈ E w.1}
  have m : MeasurableSet G := by
    exact FreshTape.sections meas
  exact m.preimage ((measurable_seedWithPrefix lo r).prodMk measurable_id)

omit [MeasurableSpace Ω] in
theorem attach_rerun (r : Fin M → Bits n) (p : Fin lo → Bits n) :
    attach p ⁻¹' rerun E lo r = attach p ⁻¹' E (overwrite r p) := by
  ext ω
  simp only [Set.mem_preimage, rerun, Set.mem_ofPred_eq, seedWithPrefix_attach]

theorem integral_attach_eq (h : lo ≤ M) (meas : ∀ x, MeasurableSet (E x)) :
    (∫ r, (law μ (uniform n)).real (attach (truncate h r) ⁻¹' E r) ∂block (uniform n) M) =
      ∫ r, (law μ (uniform n)).real (rerun E lo r) ∂block (uniform n) M := by
  let f := fun (r : Fin M → Bits n) (p : Fin lo → Bits n) ↦
    (law μ (uniform n)).real (attach p ⁻¹' E (overwrite r p))
  have rhs (r) : (law μ (uniform n)).real (rerun E lo r) =
      ∫ p, f r p ∂block (uniform n) lo := by
    rw [split_real μ (uniform n) lo (measurable_rerun E lo r meas),
      integral_fintype Integrable.of_finite]
    exact sum_congr rfl fun p _ ↦ by rw [attach_rerun, smul_eq_mul, mul_comm]
  simp_rw [rhs]
  rw [← block_exchange h f]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r ↦ ?_
  simp only [f,overwrite_twice h,integral_const,probReal_univ,one_smul]

end Proofs.BeeKEM.Security.Live.Phase
