module

public import Proofs.BeeKEM.PPT.Frontier.RecordAgreement
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Lottery.Retry (Dense mean mean_const mean_diff)
open scoped ENNReal

private theorem repeat_interval {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {w d : Nat}
    (hp : 0 < w) (hd : 0 < d) (r : Nat) (score : Ω → Prop) (p : Ω → Fin w → Bool)
    (bad : Set Ω)
    (ok : ∀ x, x ∉ bad → score x → (∃ j, p x j = true) → Dense d (p x))
    (meas : ∀ R : Prop → (Fin w → Bool) → Prop, MeasurableSet {x | R (score x) (p x)}) :
    let full := μ.real {x | score x ∧ ¬ ∃ j, p x j = true}
    let trial := mean (fun v : Fin (w^(d*r)) ↦ μ.real
      {x | score x ∧ ¬ ∃ j, p x (finFunctionFinEquiv.symm v j) = true})
    full ≤ trial ∧ trial ≤ full + (μ.real bad + 1 / (2:ℝ)^r) := by
  classical
  let E := {x | score x ∧ ¬ ∃ j, p x j = true}
  let X (v : Fin (w^(d*r))) := {x | score x ∧ ¬ ∃ j, p x (finFunctionFinEquiv.symm v j) = true}
  let test (b : Prop) (a : Fin w → Bool) : Fin w → Bool :=
    if b ∧ (∃ j, a j = true) then a else fun _ ↦ true
  let probe (x : Ω) := test (score x) (p x)
  let Y (v : Fin (w^(d*r))) := {x | ∀ j, probe x (finFunctionFinEquiv.symm v j) = false}
  have amp := Phase.Private.Window.Sampler.amplify μ hp hd probe r
    (fun R ↦ meas (fun b a ↦ R (test b a)))
  have low : {x | ¬ Dense d (probe x)} ⊆ bad := by
    intro x sparse
    by_contra good
    apply sparse
    unfold probe test
    split
    · rename_i hit
      exact ok x good hit.1 hit.2
    · simpa [Lottery.Retry.Dense, Lottery.Retry.hits] using Nat.le_mul_of_pos_left w hd
  have lower (v : Fin (w^(d*r))) : μ.real E ≤ μ.real (X v) := by
    refine measureReal_mono ?_
    rintro x ⟨sc, missed⟩
    exact ⟨sc, fun ⟨j, hit⟩ ↦ missed ⟨_, hit⟩⟩
  have upper (v : Fin (w^(d*r))) : μ.real (X v) ≤ μ.real E + μ.real (Y v) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le E (Y v))
    rintro x ⟨sc, missed⟩
    by_cases any : ∃ j, p x j = true
    · right
      intro j
      simp only [probe, test, ite_eq_left (And.intro sc any)]
      exact Bool.eq_false_iff.mpr (fun hit ↦ missed ⟨j, hit⟩)
    · exact Or.inl ⟨sc, any⟩
  have size : 0 < w^(d*r) := Nat.pow_pos hp
  constructor
  · exact (mean_const size (μ.real E)).symm.le.trans (Common.Sample.mean_le lower)
  · refine (Common.Sample.mean_le upper).trans ?_
    rw [Common.Sample.mean_add (fun _ ↦ μ.real E) (fun v ↦ μ.real (Y v)), mean_const size]
    exact add_le_add le_rfl (amp.trans (add_le_add (measureReal_mono low) le_rfl))

variable {P : Suite} {n m q h : Nat}
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

private theorem publicMiss_zero (zero : n = 0) (event : Transcript (User m) → Prop) :
    diff (publicMiss hh K e f k A i S event) = 0 := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
  have same (x : Trial P n m q h) :
      outcome hh K e f k A i true x = outcome hh K e f k A i false x := by
    unfold outcome
    rw [Subsingleton.elim (ReadTree.cut (FlexEnd.At.cut i true) x.2)
      (ReadTree.cut (FlexEnd.At.cut i false) x.2)]
  simp only [diff, publicMiss, same, sub_self]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {w d : Nat} (p : Transcript (User m) → Fin w → Bool) (hp : 0 < w) (hd : 0 < d)
    (r : Nat) (ok : ∀ (x : Draw P m q h) y, Function.Injective (table x) →
      let t := transcript hh K e f k A x y
      Screen.Accept k i.val t → (∃ j, p t j = true) → Lottery.Retry.Dense d (p t))

local notation "ν" => law (draws S m q h) (uniform n)

include hp hd ok in
private theorem repeat_side (b : Bool) :
    let full := publicMiss hh K e f k A i S (fun t ↦ ∃ j, p t j = true) b
    let trial := mean (fun v : Fin (w^(d*r)) ↦ publicMiss hh K e f k A i S
      (fun t ↦ ∃ j, p t (finFunctionFinEquiv.symm v j) = true) b)
    full ≤ trial ∧ trial ≤ full + ((repeats S m q h).toReal + 1 / (2:ℝ)^r) := by
  let bad := {x : Draw P m q h | ¬ Function.Injective (table x)}
  have cost : (ν).real (bad ×ˢ Set.univ) = (repeats S m q h).toReal := by
    rw [Measure.real, law, Measure.prod_prod, measure_univ, mul_one]
    rfl
  rw [← cost]
  let tr := outcome hh K e f k A i b
  refine repeat_interval (ν) hp hd r (fun x ↦ Screen.Accept k i.val (tr x))
    (fun x ↦ p (tr x)) (bad ×ˢ Set.univ) ?_ ?_
  · intro x good
    have inj : Function.Injective (table x.1) :=
      not_not.mp (fun no ↦ good ⟨no, Set.mem_univ _⟩)
    obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
      (A (Derived.tags x.1)) x.1 (ReadTree.cut (FlexEnd.At.cut i b) x.2)
    have view : tr x = transcript hh K e f k A x.1 y := eq
    rw [view]
    exact ok x.1 y inj
  · intro R
    apply Past.measurableSet (j := FlexEnd.At.cut i b)
    intro x y eq
    simp only [Set.mem_ofPred_eq, tr, outcome, eq.1, ReadTree.cut_prefix eq.2]

include hp hd ok

theorem publicMiss_repeat_single :
    ENNReal.ofReal |mean (fun v : Fin (w^(d*r)) ↦ diff (publicMiss hh K e f k A i S
      (fun t ↦ ∃ j, p t (finFunctionFinEquiv.symm v j) = true))) -
      diff (publicMiss hh K e f k A i S (fun t ↦ ∃ j, p t j = true))| ≤
      Registration.active n (repeats S m q h) + ENNReal.ofReal (1 / (2:ℝ)^r) := by
  by_cases zero : n = 0
  · simp [publicMiss_zero hh K e f k A i S zero, mean]
  let full := publicMiss hh K e f k A i S (fun t ↦ ∃ j, p t j = true)
  let trial (v : Fin (w^(d*r))) := publicMiss hh K e f k A i S
    (fun t ↦ ∃ j, p t (finFunctionFinEquiv.symm v j) = true)
  let avg (b : Bool) := mean (fun v ↦ trial v b)
  let δ := (repeats S m q h).toReal + 1 / (2:ℝ)^r
  have interval (b : Bool) : full b ≤ avg b ∧ avg b ≤ full b + δ :=
    repeat_side hh K e f k A i S p hp hd r ok b
  have bound : |diff avg - diff full| ≤ δ := by
    rw [diff, diff, abs_sub_le_iff]
    exact ⟨by linarith only [(interval true).2, (interval false).1],
      by linarith only [(interval false).2, (interval true).1]⟩
  rw [mean_diff trial, Registration.active, ite_eq_right zero]
  exact (ENNReal.ofReal_le_ofReal bound).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ENNReal.ofReal_toReal_le le_rfl))

theorem publicMiss_repeat :
    let ε := Registration.active n (repeats S m q h) + ENNReal.ofReal (1 / (2:ℝ)^r)
    ENNReal.ofReal |mean (fun v : Fin (w^(d*r)) ↦ diff (publicMiss hh K e f k A i S
      (fun t ↦ ∃ j, p t (finFunctionFinEquiv.symm v j) = true))) -
      diff (publicMiss hh K e f k A i S (fun t ↦ ∃ j, p t j = true))| ≤ ε + ε :=
  (publicMiss_repeat_single hh K e f k A i S p hp hd r ok).trans (le_add_right le_rfl)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
