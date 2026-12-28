import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace BeeKEM.Response

open Finset

noncomputable section

variable {I : Type} [DecidableEq I]

inductive Tree (I : Type) where
  | emit : Finset I → Tree I
  | merge : Tree I → Tree I → Tree I
  | draw : ℝ → Tree I → Tree I → Tree I

namespace Tree

def support : Tree I → Finset I
  | .emit t => t
  | .merge p q | .draw _ p q => p.support ∪ q.support

def Valid : Tree I → Prop
  | .emit _ => True
  | .merge p q => p.Valid ∧ q.Valid ∧ Disjoint p.support q.support
  | .draw a p q => p.Valid ∧ q.Valid ∧ 0 ≤ a ∧ a ≤ 1

def avg : Tree I → (Finset I → ℝ) → ℝ
  | .emit s, f => f s
  | .merge p q, f => p.avg fun s ↦ q.avg fun t ↦ f (s ∪ t)
  | .draw a p q, f => a * p.avg f + (1-a) * q.avg f

def eval (x : I → ℝ) : Tree I → ℝ
  | .emit s => ∏ i ∈ s, x i
  | .merge p q => eval x p * eval x q
  | .draw a p q => a * eval x p + (1-a) * eval x q

theorem agree (p : Tree I) {f g : Finset I → ℝ}
    (h : ∀ s ⊆ p.support, f s = g s) : p.avg f = p.avg g := by
  induction p generalizing f g with
  | emit t => exact h t Subset.rfl
  | merge p q hp hq =>
    rw [avg,avg]
    refine hp fun s hs ↦ hq fun t ht ↦ ?_
    exact h _ (union_subset_union hs ht)
  | draw a p q hp hq =>
    rw [avg,avg]
    have lp := hp (f:=f) (g:=g) fun s hs ↦ h s (hs.trans subset_union_left)
    have lq := hq (f:=f) (g:=g) fun s hs ↦ h s (hs.trans subset_union_right)
    rw [lp,lq]

theorem scale (p : Tree I) (f : Finset I → ℝ) (a : ℝ) :
    p.avg (fun s ↦ a * f s) = a * p.avg f := by
  induction p generalizing f with
  | emit => rfl
  | merge p q hp hq =>
    rw [avg,avg]
    simp_rw [hq]
    rw [hp]
  | draw b p q hp hq =>
    rw [avg,avg,hp,hq]
    ring

theorem scale' (p : Tree I) (f : Finset I → ℝ) (a : ℝ) :
    p.avg (fun s ↦ f s * a) = p.avg f * a := by
  simpa only [mul_comm a] using p.scale f a

theorem one (p : Tree I) : p.avg (fun _ ↦ 1) = 1 := by
  induction p with
  | emit => rfl
  | merge p q hp hq => rw [avg,hq,hp]
  | draw b p q hp hq => rw [avg,hp,hq]; ring

theorem product (p : Tree I) (x : I → ℝ) (h : p.Valid) :
    p.avg (fun s ↦ ∏ i ∈ s, x i) = eval x p := by
  induction p with
  | emit => rfl
  | draw b p q hp hq => rw [avg,eval,hp h.1,hq h.2.1]
  | merge p q hp hq =>
    obtain ⟨vp,vq,d⟩ := h
    rw [avg,eval,← hp vp,← hq vq,← scale']
    refine p.agree fun s hs ↦ ?_
    rw [← scale]
    refine q.agree fun t ht ↦ ?_
    exact prod_union (Disjoint.mono hs ht d)

variable [Fintype I]

theorem factor (s : Finset I) (x y : I → ℝ) (hx : ∀ i, x i ≠ 0) :
    (∏ i, if i ∈ s then y i else x i) = (∏ i, x i) * (∏ i ∈ s, y i / x i) := by
  have e : s = univ.filter (fun i ↦ i ∈ s) := by ext i; simp
  calc
    _ = ∏ i, x i * (if i ∈ s then y i / x i else 1) := by
      refine prod_congr rfl fun i _ ↦ ?_
      split
      · exact (mul_div_cancel₀ _ (hx i)).symm
      simp
    _ = _ := by rw [prod_mul_distrib,← prod_filter,← e]

theorem binary (p : Tree I) (h : p.Valid) (x y : I → ℝ) (hx : ∀ i, x i ≠ 0) :
    p.avg (fun s ↦ ∏ i, if i ∈ s then y i else x i)
      = (∏ i, x i) * eval (fun i ↦ y i / x i) p := by
  simp_rw [factor _ x y hx]
  rw [scale,product p _ h]

theorem capital (p : Tree I) (h : p.Valid) (a : ℝ) (σ : I → ℝ)
    (hx : ∀ i, 1 - a * σ i ≠ 0) :
    p.avg (fun s ↦ ∏ i, if i ∈ s then 1 + a * σ i else 1 - a * σ i)
      = (∏ i, (1 - a * σ i)) * eval (fun i ↦ (1 + a * σ i) / (1 - a * σ i)) p :=
  p.binary h _ _ hx

def wrong (s : Finset I) (u : I → Bool) : Finset I := {i | decide (i ∈ s) ≠ u i}

theorem mistakes (s : Finset I) (u : I → Bool) (a : ℝ) :
    a ^ (wrong s u).card =
      ∏ i, if i ∈ s then (if u i then 1 else a) else (if u i then a else 1) := by
  rw [← prod_const]
  unfold wrong
  rw [prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ s <;> cases u i <;> simp [h]

theorem overlap (p : Tree I) (h : p.Valid) (a : ℝ) (ha : a ≠ 0) (u : I → Bool) :
    p.avg (fun s ↦ a ^ (wrong s u).card)
      = (∏ i, if u i then a else 1) *
          eval (fun i ↦ (if u i then 1 else a) / (if u i then a else 1)) p := by
  simp_rw [mistakes]
  refine p.binary h _ _ fun i ↦ ?_
  split
  · exact ha
  exact one_ne_zero

end Tree

end

end BeeKEM.Response
