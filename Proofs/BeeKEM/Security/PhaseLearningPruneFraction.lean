module

public import Proofs.BeeKEM.Security.PhaseLearningColorPruneFit
public import Proofs.BeeKEM.Security.PhaseLearningPruneAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction

open MeasureTheory
open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord)
open Pack (Feature Labeling)
open Pack.Labeling (Site)
open HeldOut (Trace)
open Joint (limits)

section Rounding

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B d : Nat}

theorem halve (pos : 0 < B) {y : ℝ} (nonneg : 0 ≤ y) (mass : y ≤ 1 - 1 / (B:ℝ)) :
    y^B ≤ 1 / (2:ℝ) := by
  let x := 1 / (B:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hB : (B:ℝ) ≠ 0 := by positivity
  have large : (2:ℝ) ≤ (1+x)^B := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) B
    have eq : (B:ℝ)*x = 1 := mul_div_cancel₀ _ hB
    linarith
  have small : y*(1+x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right mass (show 0 ≤ 1+x by positivity)
    change y*(1+x) ≤ (1-x)*(1+x) at h
    nlinarith [sq_nonneg x]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left large (pow_nonneg nonneg B))
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) small

theorem failure_bound (pos : 0 < B) (d : Nat) {E : Set X} (me : MeasurableSet E)
    (mass : 1 / (B:ℝ) ≤ μ.real E) :
    (Measure.pi (fun _ : Fin (B*d) ↦ μ)).real (Set.univ.pi fun _ ↦ Eᶜ) ≤ 1 / (2:ℝ)^d := by
  have le : μ.real Eᶜ ≤ 1 - 1 / (B:ℝ) := by
    rw [measureReal_compl me,show μ.real Set.univ = 1 by simp [measureReal_def]]
    exact sub_le_sub_left mass _
  have h := pow_le_pow_left₀ (pow_nonneg measureReal_nonneg B) (halve pos measureReal_nonneg le) d
  rw [← pow_mul,div_pow,one_pow] at h
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simpa only [measureReal_def,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

theorem exists_cover [Fintype I] (size : Fintype.card I ≤ 2^d) (pos : 0 < B)
    (E : I → Set X) (me : ∀ i, MeasurableSet (E i))
    (mass : ∀ i, 1 / (B:ℝ) ≤ μ.real (E i)) :
    ∃ f : Fin (B*(d+1)) → X, ∀ i, ∃ j, f j ∈ E i := by
  let ν := Measure.pi fun _ : Fin (B*(d+1)) ↦ μ
  let miss (i : I) : Set (Fin (B*(d+1)) → X) := Set.univ.pi fun _ ↦ (E i)ᶜ
  have small : ν.real (⋃ i, miss i) < 1 := by
    refine lt_of_le_of_lt (measureReal_iUnion_fintype_le miss) ?_
    apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ failure_bound pos (d+1) (me i) (mass i))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,mul_one,
      div_lt_one (by positivity : (0:ℝ) < 2^(d+1))]
    exact_mod_cast lt_of_le_of_lt size (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self d))
  by_contra! bad
  have full : (⋃ i, miss i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨i,hi⟩ := bad f
    exact Set.mem_iUnion.mpr ⟨i,fun j _ ↦ hi j⟩
  simp [full,measureReal_def,ν] at small

theorem cover_pool {Y : Type} [Fintype I] (size : Fintype.card I ≤ 2^d) (pos : 0 < B)
    (pool : Set Y) (tag : Y → I) (E : Y → Set X)
    (same : ∀ v w, tag v = tag w → E v = E w)
    (me : ∀ v ∈ pool, MeasurableSet (E v))
    (mass : ∀ v ∈ pool, 1 / (B:ℝ) ≤ μ.real (E v)) :
    ∃ f : Fin (B*(d+1)) → X, ∀ v ∈ pool, ∃ j, f j ∈ E v := by
  let tests (i : I) := {x | ∀ v ∈ pool, tag v = i → x ∈ E v}
  have ok (i : I) : MeasurableSet (tests i) ∧ 1 / (B:ℝ) ≤ μ.real (tests i) := by
    by_cases covered : ∃ v ∈ pool, tag v = i
    · obtain ⟨v,hv,rfl⟩ := covered
      have eq : tests (tag v) = E v := by
        ext x
        exact ⟨fun h ↦ h v hv rfl,fun h w _ hw ↦ (same w v hw).symm ▸ h⟩
      rw [eq]
      exact ⟨me v hv,mass v hv⟩
    have eq : tests i = Set.univ :=
      Set.eq_univ_of_forall fun _ v hv h ↦ False.elim (covered ⟨v,hv,h⟩)
    rw [eq,show μ.real Set.univ = 1 by simp [measureReal_def]]
    exact ⟨MeasurableSet.univ,(div_le_one (by positivity : 0 < (B:ℝ))).mpr
      (by exact_mod_cast (show 1 ≤ B from pos))⟩
  obtain ⟨f,hf⟩ := exists_cover size pos tests (fun i ↦ (ok i).1) (fun i ↦ (ok i).2)
  exact ⟨f,fun v hv ↦ (hf (tag v)).imp fun _ hj ↦ hj v hv rfl⟩

end Rounding

section Signatures

variable {m q W B k : Nat} {F : Feature m q W} {pool : Set (Trace m)}

abbrev Signature (m q W : Nat) :=
  (Coord m q → Bool) × (Coord m q → Bool) × (Wide.Slot q → Fin W)

def bits (m q W : Nat) := (m+1+(q+1)) + ((m+1+(q+1)) + Nat.clog 2 W*(q+1))

def slots (m q W B : Nat) := B*(bits m q W+1)

theorem signature_count (m q W : Nat) : Fintype.card (Signature m q W) ≤ 2^bits m q W := by
  simp only [Signature,Coord,User,Wide.Slot,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  unfold bits
  conv_rhs => rw [pow_add,pow_add _ (m+1+(q+1)) (Nat.clog 2 W*(q+1)),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) W) _))

def signature (F : Feature m q W) (k : Nat) (v : Trace m) : Signature m q W :=
  ((limits F k v).low,(limits F k v).high,fun j ↦ F.get j (Pack.throughRow j v.log))

theorem same_signature {v w : Trace m} (eq : signature F k v = signature F k w)
    (R : Site m q → Bool) :
    (limits F k v).Fits R ↔ (limits F k w).Fits R := by
  have lo : (limits F k v).low = (limits F k w).low := congrArg Prod.fst eq
  have hi : (limits F k v).high = (limits F k w).high := congrArg (fun s ↦ s.2.1) eq
  have same : (limits F k v).atSite = (limits F k w).atSite := by
    funext c
    cases c with
    | inl _ => rfl
    | inr j =>
      exact congrArg (fun z ↦ Sum.inr (j,Feature.key m z))
        (congrArg (fun s : Signature m q W ↦ s.2.2 j) eq)
  unfold Labeling.Limits.Fits
  rw [lo,hi,same]

def Cover (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  0 < B ∧ ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (R : X → Site m q → Bool),
    IsProbabilityMeasure μ ∧ ∀ v ∈ pool,
      MeasurableSet {x | (limits F k v).Fits (R x)} ∧
      1 / (B:ℝ) ≤ μ.real {x | (limits F k v).Fits (R x)}

theorem Cover.round (ok : Cover F k B pool) :
    Feasible F k (slots m q W B) pool := by
  obtain ⟨pos,X,inst,μ,R,prob,ok⟩ := ok
  let E (v : Trace m) := {x | (limits F k v).Fits (R x)}
  have eq (v w) (h : signature F k v = signature F k w) : E v = E w :=
    Set.ext fun x ↦ same_signature h (R x)
  obtain ⟨f,good⟩ := cover_pool (μ := μ) (signature_count m q W) pos pool
    (signature F k) E eq (fun v hv ↦ (ok v hv).1) (fun v hv ↦ (ok v hv).2)
  exact feasible_rules.mpr ⟨fun j ↦ R (f j),good⟩

theorem Cover.of_online {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (D : X → Pack.Online m q 1) (pos : 0 < B)
    (me : ∀ v ∈ pool, MeasurableSet {x | Between F k (D x) 0 v})
    (mass : ∀ v ∈ pool, 1 / (B:ℝ) ≤ μ.real {x | Between F k (D x) 0 v}) :
    Cover F k B pool := by
  refine ⟨pos,X,_,μ,(fun x ↦ ruleAt (D x) 0),inferInstance,fun v hv ↦ ?_⟩
  simpa only [between_iff_fit] using And.intro (me v hv) (mass v hv)

theorem Cover.of_feasible (pos : 0 < B) (ok : Feasible F k B pool) :
    Cover F k B pool := by
  obtain ⟨R,good⟩ := feasible_rules.mp ok
  let μ := Lottery.AddressSampler.finite (Fin B)
  have prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ,Lottery.AddressSampler.finite,Measure.uniformOfFinset_apply,
      ENNReal.div_self,Nat.ne_of_gt pos]
  refine ⟨pos,Fin B,_,μ,R,prob,fun v hv ↦ ⟨(Set.to_countable _).measurableSet,?_⟩⟩
  obtain ⟨i,hi⟩ := good v hv
  have single : μ.real {i} = 1 / (B:ℝ) := by
    simp [measureReal_def,μ,Lottery.AddressSampler.finite]
  rw [← single]
  exact measureReal_mono (Set.singleton_subset_iff.mpr hi)

theorem slots_pos (m q W : Nat) (pos : 0 < B) : 0 < slots m q W B :=
  Nat.mul_pos pos (Nat.succ_pos _)

end Signatures

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Fraction
