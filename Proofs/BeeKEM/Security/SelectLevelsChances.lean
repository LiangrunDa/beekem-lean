module

public import Proofs.BeeKEM.Security.SelectLevelsAvoid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

local notation "Y" => survey part hh K e f k A i S

open Criterion
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

local notation "θ" => critical part hh K e f k A i S

theorem critical_le_one : θ ≤ 1 :=
  (critical_le part hh K e f k A i S).trans
    (ENNReal.ofReal_le_one.mpr ((Y).risk_le_one _))

theorem batch_upper (t : Nat) :
    (Y).chance t ≤ ↑((m+1)+(i.val+1)) * (1 - (θ).toReal)^t := by
  by_cases pos : 0 < θ
  · obtain ⟨r,B,price⟩ := lower_certificate part hh K e f k A i S pos
    let _ := Fintype.ofFinite B.Next
    have sub : (Y).common t ⊆ ⋃ c : B.Next, avoid part hh K e f k A i t r B c := by
      intro x hit
      exact Set.mem_iUnion.mpr ((common_extensions part hh K e f k A i S x).mp hit r B)
    refine (measureReal_mono (μ := (Y).samples t) sub).trans
      ((measureReal_iUnion_fintype_le _).trans ?_)
    have le : (θ).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (critical_le_one part hh K e f k A i S)).trans_eq
        ENNReal.toReal_one
    calc
      _ ≤ ∑ _ : B.Next, (1 - (θ).toReal)^t := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        refine (congrArg ENNReal.toReal (avoid_rate part hh K e f k A i S t r B c)).trans_le ?_
        rw [ENNReal.toReal_pow]
        let v := extensionRate part hh K e f k A i S r B c
        have finite : v ≠ ∞ := measure_ne_top _ _
        refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ t
        rw [ENNReal.toReal_sub_of_le (show v ≤ 1 from prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
        exact sub_le_sub_left (ENNReal.toReal_mono finite (price c)) _
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr le) _)
        exact_mod_cast (Nat.card_eq_fintype_card.symm.trans_le B.next_card)
  have eq : θ = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt pos)
  rw [eq,ENNReal.toReal_zero,sub_zero,one_pow,mul_one]
  exact (show (Y).chance t ≤ 1 from (measureReal_mono (Set.subset_univ _)).trans_eq
    probReal_univ).trans (by exact_mod_cast (by omega : 1 ≤ (m+1)+(i.val+1)))

theorem batch_lower (t : Nat) :
    1 - (Y).chance t ≤ t * (↑(L * ((m+1)+(i.val+1))) * (θ).toReal) := by
  refine ((Y).lower t (Y).best).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top (critical_le_one part hh K e f k A i S)
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) finite)
    (best_le_critical part hh K e f k A i S)
  rwa [ENNReal.toReal_ofReal ((Y).risk_nonneg _), ENNReal.toReal_mul,ENNReal.toReal_natCast] at le

theorem batch_half (B : Nat) (high : 1 ≤ B * (θ).toReal) :
    (Y).chance (B * (Nat.clog 2 ((m+1)+(i.val+1))+1)) ≤ 1/2 := by
  let w := (m+1)+(i.val+1)
  let d := Nat.clog 2 w
  have le : (θ).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (critical_le_one part hh K e f k A i S)).trans_eq
      ENNReal.toReal_one
  refine (batch_upper part hh K e f k A i S _).trans ?_
  calc
    _ ≤ (2:ℝ)^d * (1/(2:ℝ)^(d+1)) :=
      mul_le_mul (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) w)
        (amplify d ENNReal.toReal_nonneg le high) (pow_nonneg (sub_nonneg.mpr le) _) (by positivity)
    _ = 1/2 := by rw [pow_succ]; field_simp

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
