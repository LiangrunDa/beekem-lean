module

public import Proofs.BeeKEM.Security.OperationHybrid

@[expose] public section

namespace Proofs.BeeKEM.Security.Position

open MeasureTheory SingleChallenge IdealSecret FreshTape

abbrev Prefix (K : Type) (q : Nat) := (↥(Finset.range q)) → K

variable {Ω K T : Type} {q : Nat}

def restrict (q : Nat) (t : Nat → K) : Prefix K q := fun j ↦ t j.val

def extend (t : Prefix K q) (pad : K) (i : Nat) : K :=
  if h : i ∈ Finset.range q then t ⟨i, h⟩ else pad

theorem read_prefix (q : Nat) (t : Nat → K) (pad : K) :
    ∀ j < q, extend (restrict q t) pad j = t j := by
  intro j hj
  simp [extend, restrict, hj]

variable (D : Ω → ReadTree K T) (P : T → Prop)

def single (q i : Nat) (b : Bool) : Set ((Ω × Prefix K q) × K) :=
  {z | observe P b z.2 ((D z.1.1).probe i (extend z.1.2 z.2))}

variable [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure Ω) (ν : Measure K)
    [IsProbabilityMeasure ν]

noncomputable abbrev block (q : Nat) := Measure.pi fun _ : ↥(Finset.range q) ↦ ν

noncomputable abbrev finiteLaw (q : Nat) := (μ.prod (block ν q)).prod ν

theorem restrict_preserving (q : Nat) :
    MeasurePreserving (restrict (K := K) q) (series ν) (block ν q) :=
  ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val,
    Measure.infinitePi_map_restrict (fun _ : Nat ↦ ν)⟩

def scatter (q : Nat) (z : Ω × K × (Nat → K)) : (Ω × Prefix K q) × K :=
  ((z.1, restrict q z.2.2), z.2.1)

variable [SFinite μ]

theorem scatter_preserving (q : Nat) :
    MeasurePreserving (scatter q) (μ.prod (ν.prod (series ν))) (finiteLaw μ ν q) :=
  ((measurePreserving_prodAssoc μ (block ν q) ν).symm _).comp
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap.comp
      ((MeasurePreserving.id ν).prod (restrict_preserving ν q))))

variable [Countable Ω] [Countable K] [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]

theorem single_eq {i : Nat} (hi : i ≤ q) (b : Bool) :
    (law μ ν).real (event D P i b) = (finiteLaw μ ν q).real (single D P q i b) := by
  have L := (MeasurePreserving.id μ).prod (preserving ν i)
  have R := scatter_preserving μ ν q
  change (μ.prod (series ν)).real _ = _
  rw [← L.measureReal_preimage (event_past D P i b).measurableSet.nullMeasurableSet,
    ← R.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (Measure.real _)
  ext z
  have before : ∀ j < i, replace i z.2 j = extend (restrict q z.2.2) z.2.1 j := by
    intro j hj
    rw [replace, Function.update_of_ne hj.ne, read_prefix _ _ _ j (hj.trans_le hi)]
  have same := (D z.1).probe_prefix before
  simp only [Set.mem_preimage, event, single, Set.mem_ofPred_eq, scatter, Prod.map_fst,
    Prod.map_snd, id_eq, same]
  simp [replace]

end Proofs.BeeKEM.Security.Position
