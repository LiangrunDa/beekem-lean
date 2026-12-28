module

public import Proofs.BeeKEM.PPT.Frontier.TallyTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Sampler.Bucket (half)
open Lottery.Retry (mean)

private theorem scaled_sum {n : Nat} (f : Fin 2 → Fin (half n) → ℝ) :
    (2 * (half n : ℝ)) * (mean fun b ↦ mean (f b)) =
      ∑ a, (f 0 a + f 1 a) := by
  have pos : (half n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt (Sampler.Bucket.up n))
  rw [mean, Fin.sum_univ_two, Nat.cast_ofNat, mul_comm 2, mul_assoc, mul_div_cancel₀ _ two_ne_zero,
    mean, mean, ← add_div, mul_div_cancel₀ _ pos, Finset.sum_add_distrib]

private theorem mean_neg {n : Nat} (f : Fin n → ℝ) :
    mean (fun i ↦ -f i) = -mean f := by
  rw [mean, Finset.sum_neg_distrib, neg_div, mean]

theorem signed_sum (m q N : Nat → Nat) (z : Nat)
    (v : Fin (Phase.Private.count (Tally.width m q N) z) → ℝ)
    (w : Bool → Nat → Fin (Phase.Private.count N z) → ℝ) (X : Bool → Nat → ℝ)
    (eval : ∀ (b : Fin 2) (a : Fin (half (Copies.seats (m z) (q z))))
        (t : Fin (Phase.Private.count N z)),
      v (ticket m q N z b a t) = if a.val < Copies.seats (m z) (q z) then
        if b.val = 0 then w true a.val t else -(w false a.val t) else 0)
    (delta : ∀ (b : Bool) (a : Nat), a < Copies.seats (m z) (q z) →
      mean (w b a) = X b a - X b (a+1)) :
    (2 * (half (Copies.seats (m z) (q z)) : ℝ)) * mean v =
      (X true 0 - X false 0) -
        (X true (Copies.seats (m z) (q z)) - X false (Copies.seats (m z) (q z))) := by
  let n := Copies.seats (m z) (q z)
  let f := fun (b : Fin 2) (a : Fin (half n)) ↦ mean fun t ↦ v (ticket m q N z b a t)
  have split : mean v = mean (fun b ↦ mean (f b)) := by
    refine (Extra.split (fun _ ↦ 1) (Extra.width (offsetBits m q) N) z v).trans ?_
    refine congrArg mean (funext fun b ↦ ?_)
    exact Extra.split (offsetBits m q) N z fun i ↦
      v (Extra.join (fun _ ↦ 1) (Extra.width (offsetBits m q) N) z (b,i))
  rw [split, scaled_sum]
  have lower : n ≤ half n := (Nat.le_succ n).trans (Sampler.Bucket.up n)
  have result := Batch.Path.Boundary.clip_sum (fun i ↦ X true i - X false i) n
    (fun a ↦ f 0 a + f 1 a)
  rw [min_eq_right lower] at result
  symm
  apply result
  · intro a lt
    unfold n at lt
    simp only [f, eval, ite_eq_left lt, Fin.val_zero, Fin.val_one, one_ne_zero, ite_true, ite_false]
    rw [mean_neg, delta true _ lt, delta false _ lt]
    ring
  · intro a le
    unfold n at le
    simp only [f, eval, ite_eq_right (Nat.not_lt.mpr le),
      Lottery.Retry.mean_const (Phase.Private.positive N z), add_zero]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
