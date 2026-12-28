module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFraction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction

open MeasureTheory
open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord)
open Pack (Feature Labeling)
open Pack.Labeling (Site)
open HeldOut (Trace)
open Joint (limits)

variable {m q W B k : Nat} {F : Feature m q W} {pool : Set (Trace m)}

def Independent (F : Feature m q W) (k : Nat) (s : Set (Trace m)) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, edge F k v w = false

theorem independent_iff {s : Set (Trace m)} :
    Independent F k s ↔ ∃ R, ∀ v ∈ s, (limits F k v).Fits R := by
  have eq : Independent F k s ↔ Feasible F k 1 s := by
    rw [feasible_iff]
    constructor
    · intro h
      exact ⟨fun _ ↦ 0,fun v w clash ↦
        False.elim (Bool.false_ne_true ((h _ v.2 _ w.2).symm.trans clash))⟩
    rintro ⟨d,good⟩ v hv w hw
    exact Bool.eq_false_iff.mpr fun clash ↦
      good ⟨v,hv⟩ ⟨w,hw⟩ clash (Subsingleton.elim _ _)
  rw [eq,feasible_rules]
  constructor
  · rintro ⟨R,hit⟩
    refine ⟨R 0,fun v hv ↦ ?_⟩
    obtain ⟨i,hi⟩ := hit v hv
    exact (Subsingleton.elim i (0 : Fin 1)) ▸ hi
  rintro ⟨R,hit⟩
  exact ⟨fun _ ↦ R,fun v hv ↦ ⟨0,hit v hv⟩⟩

def Mixture (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  0 < B ∧ ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (A : X → Set (Trace m)),
    IsProbabilityMeasure μ ∧ (∀ x, Independent F k (A x)) ∧ ∀ v ∈ pool,
      MeasurableSet {x | v ∈ A x} ∧ 1 / (B:ℝ) ≤ μ.real {x | v ∈ A x}

theorem Cover.mixture (ok : Cover F k B pool) : Mixture F k B pool := by
  obtain ⟨pos,X,inst,μ,R,prob,hit⟩ := ok
  exact ⟨pos,X,inst,μ,(fun x ↦ {v | (limits F k v).Fits (R x)}),prob,
    (fun x ↦ independent_iff.mpr ⟨R x,fun _ h ↦ h⟩),hit⟩

abbrev Index (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) :=
  {s : Signature m q W // ∃ v ∈ pool, signature F k v = s}

noncomputable def exampleOf (i : Index F k pool) : Trace m := i.property.choose

theorem inside (i : Index F k pool) : exampleOf i ∈ pool :=
  i.property.choose_spec.1

theorem stamp (i : Index F k pool) : signature F k (exampleOf i) = i.val :=
  i.property.choose_spec.2

theorem index_count (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) :
    Nat.card (Index F k pool) ≤ 2^bits m q W := by
  apply le_trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  rw [Nat.card_eq_fintype_card]
  exact signature_count m q W

abbrev Pattern (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) :=
  {p : Index F k pool → Bool //
    ∀ i j, p i = true → p j = true → edge F k (exampleOf i) (exampleOf j) = false}

def Mass (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  0 < B ∧ ∃ μ : Measure (Pattern F k pool), IsProbabilityMeasure μ ∧
    ∀ i, 1 / (B:ℝ) ≤ μ.real {p | p.val i = true}

theorem Mixture.mass (ok : Mixture F k B pool) : Mass F k B pool := by
  classical
  obtain ⟨pos,X,inst,μ,A,prob,stable,hit⟩ := ok
  let f : X → Pattern F k pool := fun x ↦
    ⟨fun i ↦ decide (exampleOf i ∈ A x),
      fun i j hi hj ↦ stable x _ (of_decide_eq_true hi) _ (of_decide_eq_true hj)⟩
  have read (i : Index F k pool) :
      f ⁻¹' {p | p.val i = true} = {x | exampleOf i ∈ A x} := by
    ext x
    simp [f]
  have me : Measurable f := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    change MeasurableSet (f ⁻¹' {p | p.val i = true})
    rw [read]
    exact (hit _ (inside i)).1
  refine ⟨pos,μ.map f,⟨by rw [Measure.map_apply me MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,fun i ↦ ?_⟩
  rw [measureReal_def,Measure.map_apply me (Set.to_countable _).measurableSet,read]
  exact (hit _ (inside i)).2

theorem Mass.cover (ok : Mass F k B pool) : Cover F k B pool := by
  classical
  obtain ⟨pos,μ,prob,hit⟩ := ok
  let cells (p : Pattern F k pool) := {v | ∃ i, p.val i = true ∧ v = exampleOf i}
  have free (p : Pattern F k pool) : Independent F k (cells p) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact p.property i j hi hj
  choose R good using fun p ↦ independent_iff.mp (free p)
  refine ⟨pos,Pattern F k pool,_,μ,R,prob,fun v hv ↦ ⟨(Set.to_countable _).measurableSet,?_⟩⟩
  let i : Index F k pool := ⟨signature F k v,v,hv,rfl⟩
  refine (hit i).trans (measureReal_mono ?_)
  exact fun p hp ↦ (same_signature (show signature F k (exampleOf i) = signature F k v from
    stamp i) (R p)).mp (good p _ ⟨i,hp,rfl⟩)

theorem cover_iff_mixture : Cover F k B pool ↔ Mixture F k B pool :=
  ⟨Cover.mixture,fun ok ↦ ok.mass.cover⟩

theorem cover_iff_mass : Cover F k B pool ↔ Mass F k B pool :=
  ⟨fun ok ↦ ok.mixture.mass,Mass.cover⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction
