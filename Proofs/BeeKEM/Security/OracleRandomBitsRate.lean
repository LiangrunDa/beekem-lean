module

public import Proofs.BeeKEM.Security.OracleRandomBitsProgram
public import Proofs.BeeKEM.Security.LotteryCostRetryMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live.Wide.Select.Lottery.Retry (mean)
open Live.Wide.Select.Lottery.Retry.Compile (average_prob)

noncomputable def weight (w : Nat) : ℝ := w / ((2 ^ Nat.clog 2 w : Nat) : ℝ)

theorem half {w : Nat} (pos : 0 < w) : 1 ≤ 2 * weight w := by
  have le : 2 ^ Nat.clog 2 w ≤ 2 * w := by
    cases eq : Nat.clog 2 w with
    | zero => simp; omega
    | succ n =>
      rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      exact (Nat.pow_lt_of_lt_clog (by omega : n < Nat.clog 2 w)).le
  rw [weight,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast le

theorem pad_sum {w v : Nat} (le : w ≤ v) (p : Fin w → ℝ) :
    (∑ i : Fin v, if h : i.val < w then p ⟨i.val,h⟩ else 0) = ∑ i, p i := by
  let g := fun i ↦ if h : i < w then p ⟨i,h⟩ else 0
  change (∑ i : Fin v, g i) = _
  rw [Fin.sum_univ_eq_sum_range g v]
  have same : ∑ i ∈ Finset.range w, g i = ∑ i ∈ Finset.range v, g i := by
    exact Finset.sum_subset (Finset.range_mono le) fun i _ no ↦
      dite_eq_right (mt Finset.mem_range.mpr no)
  rw [← same,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt

variable {A X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (G : Generator X) (F : X → A) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure ν]

theorem rate_eq (law : G.Law μ) (f : A → Y → Bool) :
    ((uniform (Nat.clog 2 G.width)).prod ν).real
      {x | (compile G F).run f x = true} =
      weight G.width * (μ.prod ν).real {x | f (F x.1) x.2 = true} := by
  let w := Nat.clog 2 G.width
  let v := 2^w
  let E : Set (Bits w × Y) := {x | (compile G F).run f x = true}
  let T : Set (X × Y) := {x | f (F x.1) x.2 = true}
  let p := fun i : Fin G.width ↦ ν.real (Prod.mk (G.get i) ⁻¹' T)
  have mp : MeasurePreserving (rank w).symm (finite (Fin v)) (uniform w) :=
    finite_preserving _
  have a := mp.prod (MeasurePreserving.id ν)
  have b := law.prod (MeasurePreserving.id ν)
  change ((uniform w).prod ν).real E = weight G.width * (μ.prod ν).real T
  rw [← a.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet,
    ← b.measureReal_preimage (Set.to_countable T).measurableSet.nullMeasurableSet,
    average_prob _ (Set.to_countable _).measurableSet,average_prob _ (Set.to_countable _).measurableSet]
  have each (i : Fin v) :
      ν.real (Prod.mk i ⁻¹' (Prod.map (rank w).symm id ⁻¹' E)) =
        if h : i.val < G.width then p ⟨i.val,h⟩ else 0 := by
    have val := value G F ((rank w).symm i)
    rw [show rank (Nat.clog 2 G.width) ((rank w).symm i) = i from (rank w).apply_symm_apply i] at val
    by_cases hi : i.val < G.width
    · rw [dite_eq_left hi] at val ⊢
      apply congrArg (Measure.real ν)
      ext y
      change (compile G F).run f ((rank w).symm i,y) = true ↔ _
      rw [Program.run]
      simp only [val]
      rfl
    · rw [dite_eq_right hi] at val ⊢
      have empty : Prod.mk i ⁻¹' (Prod.map (rank w).symm id ⁻¹' E) = ∅ := by
        ext y
        change (compile G F).run f ((rank w).symm i,y) = true ↔ False
        simp only [Program.run,val,Bool.false_eq_true]
      rw [empty,measureReal_empty]
  simp only [mean,each]
  rw [pad_sum (Nat.le_pow_clog (by decide : 1 < 2) G.width)]
  change (∑ i, p i) / v = ((G.width : ℝ) / v) * ((∑ i, p i) / G.width)
  have nz : (G.width : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.pos.ne'
  field_simp

noncomputable def Program.gap (p : Program A) (ν : Measure Y) (f : Bool → A → Y → Bool) : ℝ :=
  Atomic.gap ((uniform p.width).prod ν) (fun b ↦ p.run (f b))

theorem gap_eq (law : G.Law μ) (f : Bool → A → Y → Bool) :
    (compile G F).gap ν f =
      weight G.width * Atomic.gap (μ.prod ν) (fun b w ↦ f b (F w.1) w.2) := by
  erw [Program.gap,Atomic.gap,Atomic.gap,rate_eq G F μ ν law (f true),rate_eq G F μ ν law (f false),
    ← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight G.width by unfold weight; positivity)]

theorem gap_bound (law : G.Law μ) (f : Bool → A → Y → Bool) :
    Atomic.gap (μ.prod ν) (fun b w ↦ f b (F w.1) w.2) ≤ 2 * (compile G F).gap ν f := by
  rw [gap_eq G F μ ν law,← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (half G.pos)

end Proofs.BeeKEM.Security.Oracle.RandomBits
