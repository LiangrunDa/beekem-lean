module

public import Scratch.BeeKEMPPT.Research.fresh_machine.CountGrid

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ} {w : Mass n} {S K : Type} [Fintype S] [Fintype K] [DecidableEq K]
    (C : Counts w S)

structure Rounding (K : Type) (q : ℕ) where
  key : S → K
  no : K → ℝ
  yes : K → ℝ
  nn : ∀ k, 0 ≤ no k
  yn : ∀ k, 0 ≤ yes k
  left : ∀ s, no (key s) ≤ C.no s ∧ C.no s ≤ factor q * no (key s)
  right : ∀ s, yes (key s) ≤ C.yes s ∧ C.yes s ≤ factor q * yes (key s)

variable {C} {q : ℕ} (R : Rounding C K q)

def record : Counts w K where
  no := R.no
  yes := R.yes
  left p := pushed R.key (C.left p)
  right p := pushed R.key (C.right p)
  cno := R.nn
  cyes := R.yn
  lnn p := pushed_nn R.key _ (C.lnn p)
  rnn p := pushed_nn R.key _ (C.rnn p)
  impossibleL p k h := by
    apply pushed_zero
    intro s hs
    apply C.impossibleL
    apply le_antisymm _ (C.cno _)
    simpa only [hs,h,mul_zero] using (R.left s).2
  impossibleR p k h := by
    apply pushed_zero
    intro s hs
    apply C.impossibleR
    apply le_antisymm _ (C.cyes _)
    simpa only [hs,h,mul_zero] using (R.right s).2
  lmass p hp := (pushed_sum _ _).trans (C.lmass p hp)
  rmass p hp := (pushed_sum _ _).trans (C.rmass p hp)

theorem before_record (p : Path) :
    before (record R) p =
      ∑ s, (C.left p s + C.right p s) * log (R.no (R.key s) + R.yes (R.key s)) := by
  let h := fun k ↦ log (R.no k + R.yes k)
  simp only [before,record,add_mul,sum_add_distrib]
  rw [pushed_price R.key (C.left p) h,pushed_price R.key (C.right p) h]

theorem after_record (p : Path) :
    after (record R) p =
      ∑ s, (C.left p s * log (R.no (R.key s)) + C.right p s * log (R.yes (R.key s))) := by
  simp only [after,record,sum_add_distrib]
  rw [pushed_price R.key (C.left p) (fun k ↦ log (R.no k)),
    pushed_price R.key (C.right p) (fun k ↦ log (R.yes k))]

theorem down_log {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : y ≤ x ∧ x ≤ factor q*y) : a*log y ≤ a*log x := by
  rcases hy.eq_or_lt with e|e
  · have k := h.2
    rw [← e,mul_zero] at k
    rw [← e,le_antisymm k hx]
  exact mul_le_mul_of_nonneg_left (log_le_log e h.1) ha

theorem up_log {x y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hz : x = 0 → a = 0)
    (h : y ≤ x ∧ x ≤ factor q*y) : a*log x ≤ a*log y + (1/(q:ℝ))*a := by
  rcases hy.eq_or_lt with e|e
  · have g := h.2
    rw [← e,mul_zero] at g
    rw [hz (le_antisymm g (hy.trans h.1))]
    simp
  have t := log_le_log (e.trans_le h.1) h.2
  rw [log_mul (lt_of_lt_of_le zero_lt_one (factor_one q)).ne' e.ne'] at t
  linarith [mul_le_mul_of_nonneg_left t ha, mul_le_mul_of_nonneg_left (factor_log q) ha]

theorem before_le (p : Path) : before (record R) p ≤ before C p := by
  rw [before_record,before]
  refine sum_le_sum ?_
  intro s _
  refine down_log (q := q) (add_nonneg (C.cno s) (C.cyes s))
    (add_nonneg (R.nn _) (R.yn _)) (add_nonneg (C.lnn p s) (C.rnn p s))
    ⟨add_le_add (R.left s).1 (R.right s).1,?_⟩
  rw [mul_add]
  exact add_le_add (R.left s).2 (R.right s).2

theorem after_le (p : Path) (hp : p.length < n) :
    after C p ≤ after (record R) p + 1/(q:ℝ)*w.val p := by
  rw [after_record,w.split p hp,← C.lmass p hp,← C.rmass p hp,← sum_add_distrib,
    mul_sum,← sum_add_distrib,after]
  exact sum_le_sum fun s _ ↦ by
    linarith [up_log (R.nn _) (C.lnn p s) (C.impossibleL p s) (R.left s),
      up_log (R.yn _) (C.rnn p s) (C.impossibleR p s) (R.right s)]

theorem record_compatible {P : Potential} (h : Compatible C P 0) :
    Compatible (record R) P (1/(q:ℝ)) := by
  intro p hp
  linarith [before_le R p,after_le R p hp,h p hp]

def bounded (C : Counts w S) (b : ℕ) : Prop :=
  ∀ s, (C.no s = 0 ∨ 1 ≤ C.no s) ∧ C.no s ≤ 2^b ∧
    (C.yes s = 0 ∨ 1 ≤ C.yes s) ∧ C.yes s ≤ 2^b

def mesh (C : Counts w S) {b : ℕ} (hc : bounded C b) (hq : 0 < q) :
    Rounding C (Bucket b q × Bucket b q) q where
  key s := (Classical.choose (bucket_exists hq (hc s).1 (hc s).2.1),
    Classical.choose (bucket_exists hq (hc s).2.2.1 (hc s).2.2.2))
  no k := numeral k.1
  yes k := numeral k.2
  nn _ := numeral_nn _
  yn _ := numeral_nn _
  left s := Classical.choose_spec (bucket_exists hq (hc s).1 (hc s).2.1)
  right s := Classical.choose_spec (bucket_exists hq (hc s).2.2.1 (hc s).2.2.2)

theorem packed_summary (C : Counts w S) {b : ℕ} (hc : bounded C b) (hq : 0 < q)
    {P : Potential} (h : Compatible C P 0)
    (r : ℕ) (leaf : ∀ p : Path, p.length = n → w.val p ≤ (2^r/2^n)*w.val [])
    (start : P [] ≤ log (2^b)*w.val []) (finish : 0 ≤ layer P n) :
    (((n:ℝ)-r-b)*log 2-n/q)*w.val [] ≤
      ∑ i ∈ range n, observed (record (mesh C hc hq)) i := by
  refine le_trans (le_of_eq ?_) (summary_bound _ P (record_compatible (mesh C hc hq) h)
    (by positivity) leaf start finish)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,log_pow]
  ring

end
end BeeKEM.GateFlow
