module

public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.RealStops

open Finset IdealSecret
open scoped BigOperators

variable {H X I : Type} [Fintype H] [Fintype X] [Fintype I]

def collision (f : H → I → X → ℝ) : ℝ :=
  𝔼 h, 𝔼 x, 𝔼 y, ∑ i, f h i x * f h i y

theorem collision_sq (f : H → I → X → ℝ) :
    collision f = 𝔼 h, ∑ i, (𝔼 x, f h i x)^2 := by
  unfold collision
  simp_rw [expect_sum_comm, pow_two, expect_mul_expect]

theorem selected_error (D : H → Finset I) (f : H → I → X → ℝ) :
    (𝔼 h, ∑ i ∈ D h, |𝔼 x, f h i x|) ≤
      Real.sqrt ((𝔼 h, (#(D h) : ℝ)) * collision f) := by
  rw [collision_sq]
  let g := fun h i => 𝔼 x, f h i x
  have point (h : H) : (∑ i ∈ D h, |g h i|) ≤
      Real.sqrt (#(D h) : ℝ) * Real.sqrt (∑ i, g h i ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have e := sum_mul_sq_le_sq_mul_sq (D h) (fun _ => (1 : ℝ)) (fun i => |g h i|)
    simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at e
    exact e.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ (D h)) (fun _ _ _ => sq_nonneg _))
      (by positivity))
  refine (expect_le_expect (fun h _ => point h)).trans (Real.le_sqrt_of_sq_le ?_)
  have e := expect_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt (#(D h) : ℝ))
    (fun h => Real.sqrt (∑ i, g h i ^ 2))
  have a (h : H) : 0 ≤ ∑ i, g h i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  simpa only [Real.sq_sqrt (a _), Real.sq_sqrt (Nat.cast_nonneg _)] using e

def minority (D : H → Finset I) (r u : H → I → X → ℝ) (a b : H → X → ℝ) : ℝ :=
  𝔼 h, ∑ i ∈ D h, min (𝔼 x, r h i x * a h x) (𝔼 x, u h i x * (1 - b h x))

theorem cell (r u a b : X → ℝ) (hr : ∀ x, 0 ≤ r x) (hu : ∀ x, 0 ≤ u x)
    (ha : ∀ x, a x ≤ 1) (hb : ∀ x, 0 ≤ b x) :
    (𝔼 x, (r x * a x - u x * b x)) ≤
      min (𝔼 x, r x * a x) (𝔼 x, u x * (1 - b x)) + |𝔼 x, (r x - u x)| := by
  have h1 : (𝔼 x, r x * a x) ≤ 𝔼 x, r x :=
    expect_le_expect (fun x _ => mul_le_of_le_one_right (hr x) (ha x))
  have h2 : 0 ≤ 𝔼 x, u x * b x :=
    expect_nonneg (fun x _ => mul_nonneg (hu x) (hb x))
  simp_rw [mul_sub, mul_one, expect_sub_distrib]
  rw [← min_add_add_right]
  apply le_min
  · linarith [abs_nonneg ((𝔼 x, r x) - 𝔼 x, u x)]
  · linarith [le_abs_self ((𝔼 x, r x) - 𝔼 x, u x)]

theorem direct (D : H → Finset I) (r u : H → I → X → ℝ) (a b : H → X → ℝ)
    (rp : ∀ h x, ∑ i ∈ D h, r h i x = 1) (up : ∀ h x, ∑ i ∈ D h, u h i x = 1)
    (hr : ∀ h i x, 0 ≤ r h i x) (hu : ∀ h i x, 0 ≤ u h i x)
    (ha : ∀ h x, a h x ≤ 1) (hb : ∀ h x, 0 ≤ b h x) :
    (𝔼 h, 𝔼 x, (a h x - b h x)) ≤ minority D r u a b +
      Real.sqrt ((𝔼 h, (#(D h) : ℝ)) * collision (fun h i x => r h i x - u h i x)) := by
  refine le_trans ?_ (add_le_add_right (selected_error D
    (fun h i x => r h i x - u h i x)) _)
  unfold minority
  rw [← expect_add_distrib]
  refine expect_le_expect (fun h _ => ?_)
  rw [← sum_add_distrib]
  have split (x : X) : a h x - b h x = ∑ i ∈ D h, (r h i x * a h x - u h i x * b h x) := by
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, rp, up, one_mul, one_mul]
  simp_rw [split, expect_sum_comm]
  exact sum_le_sum (fun i _ => cell _ _ _ _ (hr h i) (hu h i) (ha h) (hb h))

variable {P : Suite} {b l c : ℕ} {Ω : Type} [Fintype Ω]

abbrev OldTape (Ω : Type) (l c : ℕ) := Ω × Bits l × Bits l × Bits l × Bits c
abbrev NextTape (l b : ℕ) := Bits l × Bits b

def run (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Ω → Observe P) (real : Bool)
    (h : OldTape Ω l c) (x : NextTape l b) : ℝ :=
  let a := pair h.2.1
  let f := pair h.2.2.1
  let m := pair h.2.2.2.1
  let q := pair x.1
  let ct := P.enc (P.share a.1 f.2) m.2 (coin h.2.2.2.2)
  obs h.1 a f.1 m.1 q.1 ct (if real then P.share q.1 m.2 else e.symm x.2)

theorem split_mean (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Ω → Observe P) :
    (𝔼 ω, oneMean e pair coin (obs ω)) =
      𝔼 h, 𝔼 x, (run e pair coin obs true h x - run e pair coin obs false h x) := by
  unfold oneMean
  simp_rw [uniform_product]
  refine expect_congr rfl fun ω _ => expect_congr rfl fun i _ =>
    expect_congr rfl fun j _ => expect_congr rfl fun m _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun t _ => expect_congr rfl fun y _ => ?_
  simp [run, trial, expect_sub_distrib]

theorem oneMean_le (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Ω → Observe P)
    (D : OldTape Ω l c → Finset I)
    (r u : OldTape Ω l c → I → NextTape l b → ℝ)
    (rp : ∀ h x, ∑ i ∈ D h, r h i x = 1) (up : ∀ h x, ∑ i ∈ D h, u h i x = 1)
    (hr : ∀ h i x, 0 ≤ r h i x) (hu : ∀ h i x, 0 ≤ u h i x)
    (hs : ∀ ω a f m q ct y, obs ω a f m q ct y ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 ω, oneMean e pair coin (obs ω)) ≤
      minority D r u (run e pair coin obs true) (run e pair coin obs false) +
      Real.sqrt ((𝔼 h, (#(D h) : ℝ)) * collision (fun h i x => r h i x - u h i x)) := by
  rw [split_mean]
  exact direct _ _ _ _ _ rp up hr hu (fun h x => (hs _ _ _ _ _ _ _).2)
    (fun h x => (hs _ _ _ _ _ _ _).1)

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def mark (left : Bool → H → I → X → L) (right : Bool → H → I → X → R)
    (arm : Bool) (h : H) (v : I × L × R) (x : X) : ℝ :=
  if v.2 = (left arm h v.1 x, right arm h v.1 x) then 1 else 0

def sideEq {W : Type} [DecidableEq W] (p : Bool → H → I → X → W)
    (h : H) (i : I) (s t : Bool) (x y : X) : ℝ :=
  if p s h i x = p t h i y then 1 else 0

def compareAt (left : Bool → H → I → X → L) (right : Bool → H → I → X → R)
    (h : H) (s t : Bool) (x y : X) : ℝ :=
  ∑ i, sideEq left h i s t x y * sideEq right h i s t x y

omit [Fintype H] [Fintype X] in
theorem compare_eq (left : Bool → H → I → X → L) (right : Bool → H → I → X → R)
    (h : H) (s t : Bool) (x y : X) :
    (∑ v, mark left right s h v x * mark left right t h v y) =
      compareAt left right h s t x y := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [mark, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true, Prod.mk.injEq]
  unfold sideEq
  split_ifs <;> simp_all

theorem collision_compare (left : Bool → H → I → X → L)
    (right : Bool → H → I → X → R) :
    collision (fun h v x => mark left right true h v x - mark left right false h v x) =
      𝔼 h, 𝔼 x, 𝔼 y, ((compareAt left right h true true x y -
        compareAt left right h true false x y) -
        (compareAt left right h false true x y - compareAt left right h false false x y)) := by
  unfold collision
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, compare_eq]

theorem oneMean_compare (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Ω → Observe P)
    (D : OldTape Ω l c → Finset (I × L × R))
    (left : Bool → OldTape Ω l c → I → NextTape l b → L)
    (right : Bool → OldTape Ω l c → I → NextTape l b → R)
    (part : ∀ s h x, ∑ v ∈ D h, mark left right s h v x = 1)
    (hs : ∀ ω a f m q ct y, obs ω a f m q ct y ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 ω, oneMean e pair coin (obs ω)) ≤
      minority D (mark left right true) (mark left right false)
        (run e pair coin obs true) (run e pair coin obs false) +
      Real.sqrt ((𝔼 h, (#(D h) : ℝ)) *
        (𝔼 h, 𝔼 x, 𝔼 y, ((compareAt left right h true true x y -
          compareAt left right h true false x y) -
          (compareAt left right h false true x y - compareAt left right h false false x y)))) := by
  rw [← collision_compare]
  exact oneMean_le _ _ _ _ _ _ _ (part true) (part false)
    (fun h i x => by unfold mark; split <;> norm_num)
    (fun h i x => by unfold mark; split <;> norm_num) hs

def finish (ok : Bool) (v : ℝ) : Option Bool :=
  if ok then some (decide (v = 1)) else none

def marked (f : H → I → X → ℝ) (a : H → X → ℝ) (p : H → I → X → Bool)
    (h : H) (w : I × Option Bool) (x : X) : ℝ :=
  if finish (p h w.1 x) (a h x) = w.2 then f h w.1 x else 0

def miss (f : H → I → X → ℝ) (p : H → I → X → Bool) (h : H) (i : I) (x : X) : ℝ :=
  if p h i x then 0 else f h i x

omit [Fintype H] [Fintype I] [Fintype X] in
theorem marked_nonneg {f : H → I → X → ℝ} (hf : ∀ h i x, 0 ≤ f h i x)
    (a : H → X → ℝ) (p : H → I → X → Bool) :
    ∀ h w x, 0 ≤ marked f a p h w x := by
  intro h w x
  unfold marked
  split
  · exact hf _ _ _
  · exact le_rfl

omit [Fintype H] [Fintype I] [Fintype X] in
theorem marked_partition (D : H → Finset I) (f : H → I → X → ℝ)
    (a : H → X → ℝ) (p : H → I → X → Bool)
    (part : ∀ h x, ∑ i ∈ D h, f h i x = 1) (h : H) (x : X) :
    ∑ w ∈ D h ×ˢ univ, marked f a p h w x = 1 := by
  rw [sum_product]
  simp only [marked, sum_ite_eq, mem_univ, ite_true]
  exact part h x

omit [Fintype I] in
theorem marked_minority (D : H → Finset I) (r u : H → I → X → ℝ)
    (a b : H → X → ℝ) (p q : H → I → X → Bool)
    (hr : ∀ h i x, 0 ≤ r h i x) (hu : ∀ h i x, 0 ≤ u h i x)
    (ha : ∀ h x, a h x = 0 ∨ a h x = 1) (hb : ∀ h x, b h x = 0 ∨ b h x = 1) :
    minority (fun h => D h ×ˢ univ) (marked r a p) (marked u b q) a b =
      minority D (miss r p) (miss u q) a b := by
  refine expect_congr rfl fun h _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  have zero (x : X) : marked r a p h (i,some false) x * a h x = 0 := by
    rcases ha h x with e|e <;> simp [marked,finish,e]
  have one (x : X) : marked u b q h (i,some true) x * (1-b h x) = 0 := by
    rcases hb h x with e|e <;> simp [marked,finish,e]
  have ap : 0 ≤ 𝔼 x, marked r a p h (i,some true) x * a h x :=
    expect_nonneg fun x _ => mul_nonneg (marked_nonneg hr _ _ _ _ _) (by
      rcases ha h x with e|e <;> simp [e])
  have bp : 0 ≤ 𝔼 x, marked u b q h (i,some false) x * (1 - b h x) :=
    expect_nonneg fun x _ => mul_nonneg (marked_nonneg hu _ _ _ _ _) (by
      rcases hb h x with e|e <;> simp [e])
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [zero, one, expect_const_zero, min_eq_right ap, min_eq_left bp, add_zero]
  have none_eq (f : H → I → X → ℝ) (v : H → X → ℝ) (g : H → I → X → Bool) (x : X) :
      marked f v g h (i,none) x = miss f g h i x := by
    cases e : g h i x <;> simp [marked,finish,miss,e]
  simp_rw [none_eq]

theorem oneMean_miss (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Ω → Observe P)
    (D : OldTape Ω l c → Finset I)
    (r u : OldTape Ω l c → I → NextTape l b → ℝ)
    (p q : OldTape Ω l c → I → NextTape l b → Bool)
    (rp : ∀ h x, ∑ i ∈ D h, r h i x = 1) (up : ∀ h x, ∑ i ∈ D h, u h i x = 1)
    (hr : ∀ h i x, 0 ≤ r h i x) (hu : ∀ h i x, 0 ≤ u h i x)
    (hs : ∀ ω a f m v ct y, obs ω a f m v ct y = 0 ∨ obs ω a f m v ct y = 1) :
    let real := run e pair coin obs true
    let ideal := run e pair coin obs false
    (𝔼 ω, oneMean e pair coin (obs ω)) ≤
      minority D (miss r p) (miss u q) real ideal +
      Real.sqrt ((𝔼 h, (#(D h) : ℝ) * 3) *
        collision (fun h i x => marked r real p h i x - marked u ideal q h i x)) := by
  intro real ideal
  have h0 : ∀ ω a f m v ct y, obs ω a f m v ct y ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω a f m v ct y
    rcases hs ω a f m v ct y with h|h <;> simp [h]
  have step := oneMean_le e pair coin obs (fun h => D h ×ˢ univ)
    (marked r real p) (marked u ideal q)
    (marked_partition D r real p rp) (marked_partition D u ideal q up)
    (marked_nonneg hr real p) (marked_nonneg hu ideal q) h0
  have yes (h x) : real h x = 0 ∨ real h x = 1 := hs _ _ _ _ _ _ _
  have no (h x) : ideal h x = 0 ∨ ideal h x = 1 := hs _ _ _ _ _ _ _
  rw [marked_minority D r u real ideal p q hr hu yes no] at step
  have card (h) : (#(D h ×ˢ (univ : Finset (Option Bool))) : ℝ) = (#(D h) : ℝ) * 3 := by
    norm_num [card_product]
  simp_rw [card] at step
  exact step

end Proofs.BeeKEM.Security.ScalarTransfer.Record.RealStops
end
