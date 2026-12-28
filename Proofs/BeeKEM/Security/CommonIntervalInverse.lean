module

public import Proofs.BeeKEM.Security.CommonIntervalSplit
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord)

variable {m q k a : Nat} {t : Transcript (User m)} {use : Access m}

namespace Count

variable {n u w j z b c : Nat}

def Bound (z n w : Nat) : Prop := z * 2^n * 3^w ≤ 3^n * 4^w

theorem size (ok : Bound z n w) (le : n ≤ j) : Bound z j w := by
  induction j, le using Nat.le_induction with
  | base => exact ok
  | succ j _ ih =>
    unfold Bound at ih ⊢
    rw [pow_succ, pow_succ]
    linarith only [ih, show 0 ≤ 3^j * 4^w from Nat.zero_le _]

theorem widen (ok : Bound z n u) (le : u ≤ w) : Bound z n w := by
  induction w, le using Nat.le_induction with
  | base => exact ok
  | succ w _ ih =>
    unfold Bound at ih ⊢
    rw [pow_succ, pow_succ]
    linarith only [ih, show 0 ≤ 3^n * 4^w from Nat.zero_le _]

theorem full (le : n ≤ w) : Bound (2^n) n w := by
  apply widen _ le
  unfold Bound
  rw [← mul_pow, ← mul_pow, ← mul_pow]
  exact le_of_eq (by norm_num)

theorem step (left : Bound b (n+1) (w+1)) (right : Bound c n w) (le : z ≤ b+c) :
    Bound z (n+2) (w+1) := by
  have bigger : Bound (b+c) (n+2) (w+1) := by
    unfold Bound at left right ⊢
    simp only [pow_succ] at left ⊢
    linarith only [left, right]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)).trans bigger

theorem ratio (ok : Bound z n w) (le : w ≤ n) : 4^(n-w) * z ≤ 3^(n-w) * 2^n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  unfold Bound at ok
  have reduced : z * 2^d ≤ 3^d * 2^w := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w * 3^w by positivity)
    calc
      _ = z * 2^(w+d) * 3^w := by rw [pow_add]; ring
      _ ≤ 3^(w+d) * 4^w := ok
      _ = _ := by rw [pow_add, show (4 : Nat) = 2*2 from rfl, mul_pow]; ring
  calc
    _ = z * 2^d * 2^d := by rw [show (4 : Nat) = 2*2 from rfl, mul_pow]; ring
    _ ≤ 3^d * 2^w * 2^d := Nat.mul_le_mul_right _ reduced
    _ = _ := by rw [pow_add]; ring

theorem cube (le : 4^n ≤ 3^n * a) : 2^n ≤ a^3 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (3^n)^3 by positivity)
  calc
    _ = (2*3^3)^n := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 3, pow_mul]
    _ ≤ (4^3)^n := Nat.pow_le_pow_left (by decide) _
    _ = (4^n)^3 := by rw [← pow_mul, Nat.mul_comm 3 n, pow_mul]
    _ ≤ (3^n * a)^3 := Nat.pow_le_pow_left le _
    _ = _ := by rw [mul_pow, Nat.mul_comm]

end Count

theorem choices_bound (t : Transcript (User m)) (s : Finset (Coord m q))
    (w : Nat) (cap : ∀ u ∈ choices t s, u.card ≤ w) :
    Count.Bound (choices t s).card s.card w := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases free : IsAntichain (Needs t) (s : Set (Coord m q))
    · rw [choices_antichain free]
      exact Count.full (cap _ (mem_choices.mpr ⟨Finset.Subset.refl _, free⟩))
    obtain ⟨x, hx, y, hy, ne, dep⟩ := comparable_pair free
    have inside : ({x} : Finset (Coord m q)) ∈ choices t s :=
      mem_choices.mpr ⟨Finset.singleton_subset_iff.mpr hx, by simp⟩
    have positive : 1 ≤ w := by simpa only [Finset.card_singleton] using cap _ inside
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    have small := unrelated_card hx hy ne dep
    have left := ih _ (Finset.erase_ssubset hx) (w+1)
      (fun _ mem ↦ cap _ (choices_mono (Finset.erase_subset _ _) mem))
    have right := ih _ (unrelated_less t hx) w (by
      intro u mem
      obtain ⟨more, eq⟩ := unrelated_add hx mem
      have le := cap _ more
      omega)
    have lsize : (s.erase x).card = (s.card-2)+1 := by
      rw [Finset.card_erase_of_mem hx]
      omega
    rw [lsize] at left
    have bound := Count.step left (Count.size right (show (unrelated t s x).card ≤ s.card-2
      by omega)) (unrelated_choices t s x)
    rwa [Nat.sub_add_cancel (show 2 ≤ s.card by omega)] at bound

theorem choice_ratio (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    4^(requiredBits q use k t) * (antichains q use k t).card ≤
      3^(requiredBits q use k t) * 2^(m+1+(q+1)) := by
  have cap : ∀ u ∈ choices t (optional q use k t), u.card ≤ width q use k t :=
    fun _ mem ↦ (mem_antichains.mp mem).bound
  have le : (optional q use k t).card ≤ m+1+(q+1) :=
    (Nat.le_add_right _ _).trans_eq (card_total _)
  have limit := Count.size (choices_bound _ _ _ cap) le
  obtain ⟨s, free, eq⟩ := exists_max q use k t
  have max_le := eq.le.trans ((Finset.card_le_card free.1).trans le)
  exact Count.ratio limit max_le

theorem inverse_ratio
    (dense : ¬ Sample.scarce (Template.unrestricted m q).menu k use t a) :
    4^(requiredBits q use k t) ≤ 3^(requiredBits q use k t) * a := by
  obtain ⟨s, mem, _⟩ := exists_max q use k t
  have pos := Finset.card_pos.mpr ⟨s, mem_antichains.mpr mem⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  exact (choice_ratio q use k t).trans (Nat.mul_le_mul_left _ (not_scarce_iff.mp dense).2)

theorem inverse_cube
    (dense : ¬ Sample.scarce (Template.unrestricted m q).menu k use t a) :
    clear q use k t = true ∧ 2^(requiredBits q use k t) ≤ a^3 :=
  ⟨(not_scarce_iff.mp dense).1, Count.cube (inverse_ratio dense)⟩

theorem dense_of_bits (pass : clear q use k t = true)
    (few : 2^(requiredBits q use k t) ≤ a) :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t a := by
  have lower := not_scarce_iff.mp (not_scarce_of_width pass le_rfl)
  exact not_scarce_iff.mpr ⟨pass, lower.2.trans (Nat.mul_le_mul_right _ few)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
