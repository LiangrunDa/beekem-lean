module

public import Proofs.BeeKEM.Security.CommonIntervalPins
public import Proofs.BeeKEM.Security.CommonSampleSparse
public import Proofs.BeeKEM.Security.RetryLayout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Lottery.Retry (hits Dense bits)
open CoveringArray (Agrees)

variable {m q k d a L w : Nat} {t : Transcript (User m)} {use : Access m}

structure Template (m q L w : Nat) where
  build : Fin L → (Fin w → Bool) → Mask m q
  fallback : Fin L

namespace Template

variable (F : Template m q L w)

def menu : Menu m q (L * 2^w) where
  mask r :=
    let pair := finProdFinEquiv.symm r
    F.build pair.1 (bits w pair.2)
  fallback := finProdFinEquiv (F.fallback, ⟨0, by positivity⟩)

def Works (k : Nat) (use : Access m) (t : Transcript (User m)) (d : Nat) (j : Fin L) : Prop :=
  ∃ s : Finset (Fin w), ∃ v, s.card ≤ d ∧
    ∀ x, Agrees s v x → ValidMask use k t (F.build j x)

def Supports (k : Nat) (use : Access m) (t : Transcript (User m)) (d : Nat) : Prop :=
  ∃ j, F.Works k use t d j

variable {F} {j : Fin L}

theorem Works.count (ok : F.Works k use t d j) :
    2^w ≤ 2^d * ((hits (Sample.check F.menu k use t)).filter
      (fun r ↦ (finProdFinEquiv.symm r).1 = j)).card := by
  obtain ⟨s, v, small, valid⟩ := ok
  have low := CoveringArray.lower s v small
  rw [Fintype.card_fin] at low
  refine low.trans (Nat.mul_le_mul_left _ ?_)
  let idx := fun x ↦ finProdFinEquiv (j, (bits w).symm x)
  apply Finset.card_le_card_of_injOn idx
  · intro x hx
    have hit := (fits_iff ..).mpr (valid x (Finset.mem_filter.mp hx).2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [idx, Sample.check, menu, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hit
    · simp only [idx, Equiv.symm_apply_apply]
  · intro x _ y _ eq
    exact (bits w).symm.injective (Prod.mk.inj (finProdFinEquiv.injective eq)).2

theorem count {s : Finset (Fin L)} (ok : ∀ j ∈ s, F.Works k use t d j) :
    s.card * 2^w ≤ 2^d * (hits (Sample.check F.menu k use t)).card := by
  have low := Finset.sum_le_sum fun j hj ↦ (ok j hj).count
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_card_fiberwise_eq_card_filter] at low
  exact low.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))

theorem dense_of_many {s : Finset (Fin L)} (ok : ∀ j ∈ s, F.Works k use t d j)
    (share : L * 2^d ≤ a * s.card) :
    Dense a (Sample.check F.menu k use t) := by
  have upper := Nat.mul_le_mul_right (2^w) share
  have lower := Nat.mul_le_mul_left a (count ok)
  rw [Nat.mul_assoc a] at upper
  have total := upper.trans lower
  rw [Nat.mul_right_comm L, Nat.mul_comm (2^d), ← Nat.mul_assoc a] at total
  exact Nat.le_of_mul_le_mul_right total (by positivity)

theorem Supports.dense (ok : F.Supports k use t d) :
    Dense (L * 2^d) (Sample.check F.menu k use t) := by
  obtain ⟨j, works⟩ := ok
  apply dense_of_many (d := d) (s := {j})
  · simpa using works
  · simp

theorem Supports.not_scarce (ok : F.Supports k use t d) :
    ¬ Sample.scarce F.menu k use t (L * 2^d) := not_not.mpr ok.dense

theorem Supports.unlikely (ok : F.Supports k use t d) (r : Nat) :
    ((Lottery.Retry.failed (Sample.check F.menu k use t) (L * 2^d * r)).card : ℝ) ≤
      (((L * 2^w) ^ (L * 2^d * r) : Nat) : ℝ) * Sample.error r := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt F.fallback.isLt
  exact Sample.unlikely _ _ _ (by positivity) t ok.not_scarce

end Template

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
