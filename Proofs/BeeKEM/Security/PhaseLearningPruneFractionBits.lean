module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFraction
public import Proofs.BeeKEM.Security.PhaseLearningColorBucket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction

open MeasureTheory
open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord)
open Pack (Feature Labeling)
open Pack.Labeling (Site)
open HeldOut (Trace)
open Joint (limits)
open Pack.Labeling (Buckets Limits)
open Lottery.AddressSampler (finite)

variable {m q W B k d R : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    (D : Buckets m q d) (L : Limits m q)

def used (i : Fin d) := (Labeling.coords m q).any fun c ↦
  (L.change D.base c || L.keep D.base c) && decide (D.bit (L.atSite c) = some i)

def pins := Finset.univ.filter (fun i ↦ used D L i = true)

theorem mem_pins (i : Fin d) : i ∈ pins D L ↔
    ∃ c, (L.change D.base c = true ∨ L.keep D.base c = true) ∧
      D.bit (L.atSite c) = some i := by
  simp only [pins,Finset.mem_filter,Finset.mem_univ,true_and,used,List.any_eq_true,
    Labeling.mem_coords,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]

def applyBits (x : Fin d → Bool) : Site m q → Bool := Limits.edit D.base (D.read x)

theorem fit_iff (sep : D.Separated L) (x : Fin d → Bool) :
    L.Fits (applyBits D x) ↔ ∀ i ∈ pins D L, x i = D.marked L i := by
  rw [applyBits,L.edit_iff]
  constructor
  · intro fit i h
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro on
      obtain ⟨c,alt,atC⟩ := (mem_pins D L i).mp h
      rcases alt with must | keep
      · exact (D.marked_iff L i).mpr ⟨c,must,atC⟩
      exact False.elim ((fit c).2 ((D.read_iff x _).mpr ⟨i,atC,on⟩) keep)
    intro on
    obtain ⟨c,must,atC⟩ := (D.marked_iff L i).mp on
    obtain ⟨j,atJ,yes⟩ := (D.read_iff x _).mp ((fit c).1 must)
    exact Option.some.inj (atJ.symm.trans atC) ▸ yes
  intro eq c
  constructor
  · intro must
    obtain ⟨i,atC,_⟩ := sep c must
    refine (D.read_iff x _).mpr ⟨i,atC,?_⟩
    exact (eq i ((mem_pins D L i).mpr ⟨c,Or.inl must,atC⟩)).trans
      ((D.marked_iff L i).mpr ⟨c,must,atC⟩)
  intro on keep
  obtain ⟨i,atC,yes⟩ := (D.read_iff x _).mp on
  have mark := (eq i ((mem_pins D L i).mpr ⟨c,Or.inr keep,atC⟩)).symm.trans yes
  obtain ⟨j,must,atJ⟩ := (D.marked_iff L i).mp mark
  obtain ⟨r,key,free⟩ := sep j must
  exact free c (atC.trans (atJ.symm.trans key)) keep

variable (μ : Fin d → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]

theorem probability (sep : D.Separated L) :
    (Measure.pi μ).real {x | L.Fits (applyBits D x)} =
      ∏ i ∈ pins D L, (μ i).real {D.marked L i} := by
  let E (i : Fin d) : Set Bool := if used D L i then {D.marked L i} else Set.univ
  have eq : {x | L.Fits (applyBits D x)} = Set.univ.pi E := by
    ext x
    rw [Set.mem_ofPred_eq,fit_iff D L sep]
    constructor
    · intro h i _
      unfold E
      split
      · exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩)
      exact Set.mem_univ _
    intro h i hi
    have key := (Finset.mem_filter.mp hi).2
    simpa [E,key] using h i (Set.mem_univ _)
  rw [eq,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,pins,Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold E
  split
  · rfl
  rw [measure_univ,ENNReal.toReal_one]

theorem cover_of_product (pos : 0 < B)
    (sep : ∀ v ∈ pool, D.Separated (limits F k v))
    (large : ∀ v ∈ pool,
      1 / (B:ℝ) ≤ ∏ i ∈ pins D (limits F k v), (μ i).real {D.marked (limits F k v) i}) :
    Cover F k B pool := by
  refine ⟨pos,Fin d → Bool,_,Measure.pi μ,applyBits D,inferInstance,fun v hv ↦
    ⟨(Set.to_countable _).measurableSet,?_⟩⟩
  rw [probability D _ μ (sep v hv)]
  exact large v hv

theorem cover_of_few (sep : ∀ v ∈ pool, D.Separated (limits F k v))
    (few : ∀ v ∈ pool, (pins D (limits F k v)).card ≤ R) :
    Cover F k (2^R) pool := by
  have fair : IsProbabilityMeasure (finite Bool) := by
    constructor
    norm_num [finite,Measure.uniformOfFinset_apply,ENNReal.div_self]
  have bit (b : Bool) : (finite Bool).real {b} = 1 / 2 := by
    norm_num [finite,measureReal_def]
  apply cover_of_product D (fun _ ↦ finite Bool) (by positivity) sep
  intro v hv
  simp only [bit,Finset.prod_const,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (few v hv))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction
