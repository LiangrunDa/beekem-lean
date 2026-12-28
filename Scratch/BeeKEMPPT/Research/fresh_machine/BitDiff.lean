module

public import Scratch.BeeKEMPPT.Research.fresh_machine.FiniteReject
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.BitDiff

open Finset IdealSecret
open scoped BigOperators

variable {α : Type} [DecidableEq α] {n : ℕ}

def diff (i : α) (f : Finset α → ℝ) (T : Finset α) := f (insert i T) - f T

def coeff (f : Finset α → ℝ) (S : Finset α) :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^(#S-#T) * f T

omit [DecidableEq α] in
theorem base (f : Finset α → ℝ) : coeff f ∅ = f ∅ := by
  simp [coeff]

theorem split_coeff (f : Finset α → ℝ) {i : α} {S : Finset α} (hi : i ∉ S) :
    coeff f (insert i S) = coeff (diff i f) S := by
  unfold coeff
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have sub := mem_powerset.mp hT
  have h := card_le_card sub
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono sub hi),
    show #S+1-#T = (#S-#T)+1 by omega, Nat.add_sub_add_right, pow_succ]
  unfold diff
  ring

omit [DecidableEq α] in
theorem coeff_bound (f : Finset α → ℝ) (S : Finset α)
    (h : ∀ T ⊆ S, |f T| ≤ 1) : |coeff f S| ≤ 2^#S := by
  calc
    _ ≤ ∑ T ∈ S.powerset, |(-1 : ℝ)^(#S-#T) * f T| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S.powerset, (1 : ℝ) := by
      refine sum_le_sum fun T hT => ?_
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        h T (mem_powerset.mp hT)
    _ = _ := by simp

def part (d : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  ∑ S ∈ X.powerset, if #S ≤ d then coeff f S else 0

theorem part_zero (f : Finset α → ℝ) (X : Finset α) :
    part 0 f X = f ∅ := by
  simp [part, base]

theorem part_insert (d : ℕ) (f : Finset α → ℝ) {i : α} {X : Finset α} (hi : i ∉ X) :
    part (d+1) f (insert i X) = part (d+1) f X + part d (diff i f) X := by
  unfold part
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have ht := notMem_mono (mem_powerset.mp hT) hi
  simp only [card_insert_of_notMem ht, Nat.add_le_add_iff_right, split_coeff f ht]

def tail : ℕ → List α → (Finset α → ℝ) → ℝ
  | _, [], _ => 0
  | 0, i :: xs, f => tail 0 xs f + diff i f xs.toFinset
  | d+1, i :: xs, f => tail (d+1) xs f + tail d xs (diff i f)

theorem exact_tail (d : ℕ) (f : Finset α → ℝ) (xs : List α) (hx : xs.Nodup) :
    f xs.toFinset = part d f xs.toFinset + tail d xs f := by
  induction xs generalizing d f with
  | nil => simp [part, base, tail]
  | cons i xs ih =>
    have h := List.nodup_cons.mp hx
    have hi : i ∉ xs.toFinset := by simpa using h.1
    rw [List.toFinset_cons]
    cases d with
    | zero =>
      rw [part_zero, tail]
      have v := ih 0 f h.2
      rw [part_zero] at v
      unfold diff
      linarith
    | succ d =>
      rw [part_insert d f hi, tail]
      have v := ih (d+1) f h.2
      have w := ih d (diff i f) h.2
      unfold diff at w ⊢
      linarith

def dictionary (U : Finset α) (d : ℕ) := U.powerset.filter (fun S => #S ≤ d)

def feature (X S : Finset α) : ℝ := if S ⊆ X then 1 else 0

theorem realize {X U : Finset α} (h : X ⊆ U) (d : ℕ) (f : Finset α → ℝ) :
    part d f X = ∑ S ∈ dictionary U d, coeff f S * feature X S := by
  have eq : X.powerset.filter (fun S => #S ≤ d) =
      (dictionary U d).filter (fun S => S ⊆ X) := by
    ext S
    simp only [dictionary, mem_filter, mem_powerset]
    exact ⟨fun ⟨hS,hc⟩ => ⟨⟨hS.trans h,hc⟩,hS⟩, fun ⟨⟨_,hc⟩,hS⟩ => ⟨hS,hc⟩⟩
  unfold part
  rw [← sum_filter, eq, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  simp [feature]

theorem honest {U : Finset α} (d : ℕ) (f : Fin n → Finset α → ℝ) (xs : List α)
    (hx : xs.Nodup) (hs : xs.toFinset ⊆ U) (s : Bits n) :
    (∑ i, FiniteReject.sign (s i) * f i xs.toFinset) ≤
      FiniteReject.bound (dictionary U d) (fun i => coeff (f i)) s
      + ∑ i, FiniteReject.sign (s i) * tail d xs (f i) := by
  exact FiniteReject.true_score _ _ _ (feature xs.toFinset) _ _
    (fun j _ => by unfold feature; split <;> norm_num)
    (fun i => by rw [← realize hs, ← exact_tail d (f i) xs hx])

omit [DecidableEq α] in
theorem fair (U : Finset α) (d : ℕ) (f : Fin n → Finset α → ℝ)
    (h : ∀ i T, |f i T| ≤ 1) (t : ℝ) :
    t * (𝔼 s, FiniteReject.accept (dictionary U d) (fun i => coeff (f i)) t s) ≤
      Real.sqrt n * (#(dictionary U d) * (2 : ℝ)^d) := by
  have b := FiniteReject.cost_le (dictionary U d) (fun i => coeff (f i)) (fun _ => (2 : ℝ)^d)
    (fun j hj i => (coeff_bound (f i) j (fun T _ => h i T)).trans
      (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hj).2))
  simpa only [sum_const, nsmul_eq_mul] using (FiniteReject.fair_accept _ _ t).trans b

end Proofs.BeeKEM.Security.ScalarTransfer.Record.BitDiff
end
