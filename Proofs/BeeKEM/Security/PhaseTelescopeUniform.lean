module

public import Proofs.BeeKEM.Security.PhaseTelescope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge FreshTape Batch.Path

variable {K Ω : Type} {M lo : Nat} [MeasurableSpace K] [MeasurableSpace Ω]

def truncate (h : lo ≤ M) (p : Fin M → K) (i : Fin lo) : K := p (i.castLE h)

theorem head_preserving (ν : Measure K) [IsProbabilityMeasure ν] (lo : Nat) :
    MeasurePreserving (fun t : Nat → K ↦ fun i : Fin lo ↦ t i.val) (series ν) (block ν lo) := by
  have m : Measurable (fun t : Nat → K ↦ fun i : Fin lo ↦ t i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have p := cat_preserving ν lo
  refine ⟨m,?_⟩
  rw [← p.map_eq,Measure.map_map m p.measurable]
  have eq : ((fun t : Nat → K ↦ fun i : Fin lo ↦ t i.val) ∘
      (fun z : (Fin lo → K) × (Nat → K) ↦ cat z.1 z.2)) = Prod.fst :=
    funext fun z ↦ funext fun i ↦ cat_before z.1 z.2 i
  rw [eq, Measure.map_fst_prod, measure_univ,one_smul]

theorem truncate_preserving (ν : Measure K) [IsProbabilityMeasure ν] (h : lo ≤ M) :
    MeasurePreserving (truncate h) (block ν M) (block ν lo) := by
  have m : Measurable (truncate (K := K) h) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.castLE h)
  have p := head_preserving ν M
  refine ⟨m,?_⟩
  rw [← p.map_eq,Measure.map_map m p.measurable]
  exact (head_preserving ν lo).map_eq

theorem padded_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure K) [IsProbabilityMeasure ν] (h : lo ≤ M) :
    MeasurePreserving (fun z : (Fin M → K) × Coins Ω K ↦ attach (truncate h z.1) z.2)
      ((block ν M).prod (law μ ν)) (law μ ν) :=
  (law_preserving μ ν lo).comp
    ((truncate_preserving ν h).prod (MeasurePreserving.id (law μ ν)))

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (n N M : Nat) (u : Nat → Nat)
    (room : ∀ i : Fin N, u i.val ≤ M) (E : Nat → Set (Coins Ω (Bits n)))

abbrev Packet (Ω : Type) (n M : Nat) := (Fin M → Bits n) × Coins Ω (Bits n)

noncomputable abbrev packets := (block (uniform n) M).prod (law μ (uniform n))

def fixedEvent (i : Fin N) (b : Bool) : Set (Packet Ω n M) :=
  (fun z ↦ attach (truncate (room i) z.1) z.2) ⁻¹'
    E (if b then u i.val else u (i.val+1))

def randomEvent (b : Bool) : Set (Nat × Packet Ω n M) :=
  {ω | ∃ hi : ω.1 < N, ω.2 ∈ fixedEvent n N M u room E ⟨ω.1,hi⟩ b}

variable (meas : ∀ j, MeasurableSet (E j))
include meas

theorem fixedRate (i : Fin N) (b : Bool) :
    (packets μ n M).real (fixedEvent n N M u room E i b) = prefixRate μ n N u E i b := by
  rw [prefixRate_eq μ n N u E meas]
  exact (padded_preserving μ (uniform n) (room i)).measureReal_preimage (meas _).nullMeasurableSet

omit [IsProbabilityMeasure μ] in
theorem event_measurable (i : Fin N) (b : Bool) :
    MeasurableSet (fixedEvent n N M u room E i b) := by
  have h : Measurable (fun z : Packet Ω n M ↦ attach (truncate (room i) z.1) z.2) :=
    measurable_from_prod_countable_right fun x ↦ measurable_attach (Ω := Ω) (truncate (room i) x)
  exact h (meas _)

theorem randomRate (b : Bool) :
    ((Position.draw N).prod (packets μ n M)).real (randomEvent n N M u room E b) =
      Wave.average (prefixRate μ n N u E) b := by
  classical
  let f (i : Fin N) (c : Bool) (x : Packet Ω n M) :=
    if x ∈ fixedEvent n N M u room E i c then true else false
  have mf : ∀ i c, Measurable (f i c) := fun i c ↦
    Measurable.ite (event_measurable n N M u room E meas i c) measurable_const measurable_const
  have rate (i : Fin N) (c : Bool) :
      (packets μ n M).real {x | f i c x = true} = prefixRate μ n N u E i c := by
    simpa [f] using fixedRate μ n N M u room E meas i c
  have eq : randomEvent n N M u room E b = {x | Wave.select f b x = true} := by
    ext x
    by_cases lt : x.1 < N <;> simp [randomEvent,Wave.select,f,lt]
  rw [eq, Wave.select_law (packets μ n M) f _ mf rate]

theorem randomSigned :
    (law μ (uniform n)).real (E (u 0)) - (law μ (uniform n)).real (E (u N)) =
      (N : ℝ) * diff (fun b ↦
        ((Position.draw N).prod (packets μ n M)).real (randomEvent n N M u room E b)) := by
  simp only [randomRate μ n N M u room E meas]
  exact average_signed μ n N u E meas

theorem randomGap :
    |(law μ (uniform n)).real (E (u 0)) - (law μ (uniform n)).real (E (u N))| =
      (N : ℝ) * |diff (fun b ↦
        ((Position.draw N).prod (packets μ n M)).real (randomEvent n N M u room E b))| := by
  rw [randomSigned μ n N M u room E meas,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

end Proofs.BeeKEM.Security.Live.Phase
