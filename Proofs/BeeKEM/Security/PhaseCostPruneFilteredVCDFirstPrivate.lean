module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open scoped ENNReal

variable {m n q k t s B : Nat} {Ω : Type} [MeasurableSpace Ω]

theorem size_sub {Y : Fin n → Trace m} {Z : Fin t → Trace m} (q k : Nat)
    (le : t ≤ n) (sub : Set.range Z ⊆ Set.range Y) :
    sizeAt q k Z ≤ sizeAt q k Y + sizeAt q k Y := by
  by_cases h : sizeAt q k Y < n
  · exact passes (subsample sub (below h le_rfl))
  exact (size_le _ _ _).trans ((le.trans (le_of_not_gt h)).trans (Nat.le_add_right _ _))

noncomputable def flag (μ : Measure Ω) (X : Ω → Trace m) (q k B t : Nat) : Bool :=
  decide ((B:ℝ) < expected μ X q k t)

theorem flagged (μ : Measure Ω) (X : Ω → Trace m) (q k B t : Nat) :
    flag μ X q k B t = true ↔ (B:ℝ) < expected μ X q k t := by simp [flag]

variable (μ : Measure Ω) (X : Ω → Trace m) [IsProbabilityMeasure μ]
    [Countable Ω] [MeasurableSingletonClass Ω]

theorem expected_le (q k t : Nat) : expected μ X q k t ≤ t := by
  have h := integral_mono (integrable μ X q k t) (integrable_const (t:ℝ)) fun v ↦
    Nat.cast_le.mpr (size_le q k (X ∘ v))
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem expected_sub (q k : Nat) (le : t ≤ n) :
    expected μ X q k t ≤ 2 * expected μ X q k n := by
  let e : Fin t ↪ Fin n := ⟨Fin.castLE le,Fin.castLE_injective le⟩
  have law := Batch.Pool.read_preserving e μ
  rw [expected,drawsOf,← law.map_eq,integral_map law.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  let f := fun v : Fin n → Ω ↦ (sizeAt q k (X ∘ (v ∘ e)) : ℝ)
  have int : Integrable f (drawsOf μ n) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable t
    filter_upwards with v
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (size_le _ _ _)
  have bound (v : Fin n → Ω) : f v ≤ 2 * (sizeAt q k (X ∘ v) : ℝ) := by
    have sub : Set.range (X ∘ (v ∘ e)) ⊆ Set.range (X ∘ v) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    rw [two_mul]
    dsimp only [f]
    exact_mod_cast size_sub q k le sub
  have h := integral_mono int ((integrable μ X q k n).const_mul 2) bound
  rw [integral_const_mul] at h
  exact h

open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

noncomputable def exception (i d z k : Nat) (j : Fin (Private.count r z)) : Bool :=
  flag (Contact.draw (S z) (bits z) (m z) (q z) (h z)) (Contact.reader hh K e f A z k j.val)
    (q z) k (budget i z) (budget d z)

def Few : Prop :=
  ∃ i, ∀ d, Risk.SmallCount q (exception hh K e S f r A i d)

theorem positive (r : Nat → Nat) (z : Nat) : 0 < Fintype.card (Fin (Private.count r z)) :=
  (Private.positive r z).trans_eq (Fintype.card_fin _).symm

variable {hh K e S f r A}

theorem exception_le {i : Nat} (up : ∀ z, B z+1 ≤ budget i z) (d z k : Nat) :
    Tally.portion (exception hh K e S f r A i d z (cap (q z+1) k)) ≤
      average hh K e S f r A B (budget d) z k := by
  rw [mean_iff]
  apply Common.Sample.mean_le
  intro j
  let a := cap (q z+1) k
  by_cases yes : exception hh K e S f r A i d z a j = true
  · rw [Set.indicator_of_mem (show j ∈ {x | exception hh K e S f r A i d z (cap (q z+1) k) x = true} from yes)]
    have high := (flagged _ _ _ _ _ _).mp yes
    have lo : (B z:ℝ)+1 ≤ budget i z := by exact_mod_cast up z
    exact (le_sub_iff_add_le'.mpr (lo.trans high.le)).trans (le_max_left _ _)
  rw [Set.indicator_of_notMem (fun h ↦ yes h)]
  exact nn ..

theorem Bounded.few (ok : Bounded hh K e S f r A) : Few hh K e S f r A := by
  obtain ⟨b,pb,small⟩ := ok
  obtain ⟨i,up⟩ := dominates (pb.add (PolyBound.const 1))
  refine ⟨i,fun d ↦ (Risk.count_iff _ (positive r)).mp ?_⟩
  apply (small (budget d) (budget_poly d)).mono
  intro z k _
  have hn : 0 ≤ Tally.portion (exception hh K e S f r A i d z (cap (q z+1) k)) := by
    unfold Tally.portion
    positivity
  simp only [magnitude,Cap.amount]
  rw [abs_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal ((exception_le up d z k).trans (le_abs_self _))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem average_le (i d : Nat) {t : Nat → Nat} (up : ∀ z, t z ≤ budget d z) (z k : Nat) :
    average hh K e S f r A (double (budget i)) t z k ≤
      t z * Tally.portion (exception hh K e S f r A i d z (cap (q z+1) k)) := by
  rw [mean_iff,← mean_scale]
  apply Common.Sample.mean_le
  intro j
  let a := cap (q z+1) k
  let μ := Contact.draw (S z) (bits z) (m z) (q z) (h z)
  let X := Contact.reader hh K e f A z a j.val
  let E := {x | exception hh K e S f r A i d z (cap (q z+1) k) x = true}
  change excess μ X (q z) a (budget i z + budget i z) (t z) ≤
    t z * E.indicator (fun _ ↦ (1:ℝ)) j
  unfold excess
  by_cases high : j ∈ E
  · rw [Set.indicator_of_mem high,mul_one]
    exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (expected_le _ _ _ _ _))
      (Nat.cast_nonneg _)
  rw [Set.indicator_of_notMem high,mul_zero,Nat.cast_add]
  have low := le_of_not_gt (mt (flagged μ X (q z) a (budget i z) (budget d z)).mpr high)
  apply max_le (sub_nonpos.mpr _) le_rfl
  rw [← two_mul]
  exact (expected_sub μ X (q z) a (up z)).trans (mul_le_mul_of_nonneg_left low (by norm_num))

theorem Few.bounded (ok : Few hh K e S f r A) : Bounded hh K e S f r A := by
  obtain ⟨i,small⟩ := ok
  refine ⟨double (budget i),(budget_poly i).add (budget_poly i),fun t pt ↦ ?_⟩
  obtain ⟨d,up⟩ := dominates pt
  have low := (Risk.count_iff _ (positive r)).mpr (small d)
  apply (low.mul_poly pt).mono
  intro z k _
  simp only [magnitude,Cap.amount]
  rw [abs_of_nonneg (average_nn _ _ _ _ _ _ _ _ _ _ _),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((average_le i d up z k).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))

theorem few_iff :
    Few hh K e S f r A ↔ Bounded hh K e S f r A :=
  ⟨Few.bounded,Bounded.few⟩

theorem few_rare (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1)) :
    Few hh K e S f r A ↔ RareWindow hh K e S f r A :=
  few_iff.trans (first_iff pm pq lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
