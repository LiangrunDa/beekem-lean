module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateFlux

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

variable {K : Type} [Fintype K]

def suffix (f : Potential) : ℕ → Path → ℝ
  | 0, p => f p
  | k+1, p => (suffix f k (false::p) + suffix f k (true::p))/2

def levelMean (f : Potential) (k : ℕ) := suffix f k []

theorem suffix_add (f g : Potential) (k : ℕ) (p : Path) :
    suffix (fun q ↦ f q + g q) k p = suffix f k p + suffix g k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [suffix,ih]; ring

theorem suffix_scale (f : Potential) (c : ℝ) (k : ℕ) (p : Path) :
    suffix (fun q ↦ c * f q) k p = c * suffix f k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [suffix,ih]; ring

theorem suffix_const (c : ℝ) (k : ℕ) (p : Path) : suffix (fun _ ↦ c) k p = c := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [suffix,ih]; ring

theorem suffix_order (f g : Potential) (k : ℕ) (p : Path)
    (h : ∀ q : Path, q.length = p.length + k → f q ≤ g q) :
    suffix f k p ≤ suffix g k p := by
  induction k generalizing p with
  | zero => exact h p rfl
  | succ k ih =>
    rw [suffix,suffix]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih _ fun q hq ↦ h q (by simp only [List.length_cons] at hq; omega))
      (ih _ fun q hq ↦ h q (by simp only [List.length_cons] at hq; omega))) (by norm_num)

theorem suffix_shift (f : Potential) (k : ℕ) (p : Path) :
    suffix (fun q ↦ (f (false::q)+f (true::q))/2) k p = suffix f (k+1) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [suffix,ih,ih]
    rfl

theorem level_order (f g : Potential) (i : ℕ) (h : ∀ p : Path, p.length = i → f p ≤ g p) :
    levelMean f i ≤ levelMean g i :=
  suffix_order _ _ _ _ fun p hp ↦ h _ (by simpa using hp)

theorem level_addition (f g : Potential) (i : ℕ) :
    levelMean (fun p ↦ f p + g p) i = levelMean f i + levelMean g i :=
  suffix_add f g i []

theorem level_scale (f : Potential) (u : ℝ) (i : ℕ) :
    levelMean (fun p ↦ u*f p) i = u*levelMean f i := suffix_scale f u i []

theorem level_shift (f : Potential) (i : ℕ) :
    levelMean (fun p ↦ (f (false::p)+f (true::p))/2) i = levelMean f (i+1) :=
  suffix_shift f i []

def conditional (n : ℕ) (f : Potential) (p : Path) := suffix f (n-p.length) p

def pulse (n : ℕ) (f : Potential) (p : Path) :=
  (conditional n f (true::p)-conditional n f (false::p))/2

theorem fair_split (n : ℕ) (f : Potential) (p : Path) (hp : p.length < n) :
    conditional n f p = (conditional n f (false::p)+conditional n f (true::p))/2 := by
  unfold conditional
  rw [show n-p.length = (n-(p.length+1))+1 by omega,suffix]
  rfl

theorem conditional_order {f g : Potential} {n : ℕ} {p : Path} (hp : p.length ≤ n)
    (h : ∀ q : Path, q.length = n → f q ≤ g q) :
    conditional n f p ≤ conditional n g p :=
  suffix_order _ _ _ _ fun q hq ↦ h _ (by omega)

theorem conditional_nonneg {f : Potential} {n : ℕ} {p : Path} (hp : p.length ≤ n)
    (h : ∀ q : Path, q.length = n → 0 ≤ f q) : 0 ≤ conditional n f p := by
  have a := conditional_order (f := fun _ ↦ 0) hp h
  simpa only [conditional,suffix_const] using a

def powerAt (n : ℕ) (f : K → Potential) (p : Path) := ∑ k, (conditional n (f k) p)^2

def pulsePower (n : ℕ) (f : K → Potential) (p : Path) := ∑ k, (pulse n (f k) p)^2

theorem writing (n : ℕ) (f g : K → Potential) (p : Path) (hp : p.length < n)
    (mono : ∀ k, ∀ q : Path, q.length = n → 0 ≤ f k q ∧ f k q ≤ g k q) :
    powerAt n f p + pulsePower n f p ≤
      (powerAt n g (false::p) + powerAt n g (true::p))/2 := by
  have l (k : K) (b : Bool) :
      conditional n (f k) (b::p) ^ 2 ≤ conditional n (g k) (b::p) ^ 2 := by
    have h : (b::p).length ≤ n := hp
    exact pow_le_pow_left₀ (conditional_nonneg h fun q hq ↦ (mono k q hq).1)
      (conditional_order h fun q hq ↦ (mono k q hq).2) _
  rw [powerAt,pulsePower,powerAt,powerAt,← sum_add_distrib,← sum_add_distrib,
    div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [fair_split n (f k) p hp,pulse]
  nlinarith [l k false,l k true]

theorem spent (n : ℕ) (R : ℕ → K → Potential)
    (mono : ∀ i < n, ∀ k, ∀ q : Path, q.length = n →
      0 ≤ R i k q ∧ R i k q ≤ R (i+1) k q)
    {b : ℝ} (endcost : ∀ q : Path, q.length = n → (∑ k, (R n k q)^2) ≤ b) :
    (∑ i ∈ range n, levelMean (pulsePower n (R i)) i) ≤ b := by
  let v := fun i ↦ levelMean (powerAt n (R i)) i
  have a (i : ℕ) (hi : i < n) :
      levelMean (pulsePower n (R i)) i ≤ v (i+1) - v i := by
    have t := level_order _ _ i (fun p hp ↦ writing n _ _ p (by omega) (mono i hi))
    rw [level_addition,level_shift] at t
    unfold v
    linarith
  have q := sum_le_sum (s := range n) (fun i hi ↦ a i (mem_range.mp hi))
  rw [sum_range_sub] at q
  have l : 0 ≤ v 0 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : v n ≤ b := by
    have t := level_order (powerAt n (R n)) (fun _ ↦ b) n (fun p hp ↦ by
      simpa only [powerAt,conditional,hp,Nat.sub_self,suffix] using endcost p hp)
    unfold v levelMean
    simpa only [levelMean,suffix_const] using t
  linarith

end
end BeeKEM.GateFlow
