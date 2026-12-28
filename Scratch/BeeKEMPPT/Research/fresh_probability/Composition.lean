import Scratch.BeeKEMPPT.Research.fresh_probability.Experiment
import Scratch.BeeKEMPPT.Research.fresh_probability.Round
import Scratch.BeeKEMPPT.Research.fresh_probability.Signs

namespace BeeKEM.Research.FreshProbability

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Experiment
open scoped BigOperators

noncomputable section

attribute [local instance] Experiment.wrappedFinite Experiment.untaggedFinite

variable {C : Type} [Fintype C] [Nonempty C] {n T : ℕ}

def replay (v : C → Fin n → ℝ) (pick : Fin T → (Fin n → Bool) → C)
    (s : Fin n → Bool) : ℝ :=
  (∑ t, signed (v (pick t s)) s) / ((T : ℝ) * n)

def complexity (C : Type) [Fintype C] (n : ℕ) (a : ℝ) : ℝ :=
  (Real.log (Fintype.card C) + n * (a ^ 2 / 2)) / (a * n)

theorem replay_average [NeZero n] [NeZero T] (v : C → Fin n → ℝ)
    (hv : ∀ c i, v c i ^ 2 ≤ 1) (pick : Fin T → (Fin n → Bool) → C)
    (a : ℝ) (ha : 0 < a) :
    (𝔼 s, replay v pick s) ≤ complexity C n a := by
  have nt : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have nn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h := rounds a v hv pick
  rw [Fintype.card_fin, Fintype.card_fin] at h
  let M := Real.log (Fintype.card C) + n * (a ^ 2 / 2)
  let X := fun s ↦ ∑ t, signed (v (pick t s)) s
  have k : a * (𝔼 s, X s) ≤ (T : ℝ) * M := by
    rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine h.trans_eq ?_
    unfold M
    ring
  have e : (𝔼 s, replay v pick s) = (𝔼 s, X s) / ((T : ℝ) * n) := by
    simp only [replay, div_eq_mul_inv, ← Finset.expect_mul, X]
  rw [e, complexity, div_le_div_iff₀ (by positivity) (by positivity)]
  change _ ≤ M * _
  convert mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) n) using 1 <;> ring

section Local

variable {P : Suite} {w k : ℕ} {B E Q : Type} {Y : B → Type}

structure Layout (P : Suite) (w k n : ℕ) (B E Q : Type) (Y : B → Type) where
  left : E → B
  right : E → B
  readLeft : P.PK → (Fin n → Visible P w k) → E → ∀ v : B, Y v → Q
  readRight : P.PK → (Fin n → Visible P w k) → E → ∀ v : B, Y v → Q
  value : P.PK → (Fin n → Visible P w k) → ∀ v : B, Y v → ℝ

variable (D : Layout P w k n B E Q Y) [Fintype B]

def Represents (Z : Read P w k) : Prop :=
  ∀ p s (x : Fin n → Visible P w k), ∃ y : ∀ v, Y v,
    (∀ e, D.readLeft p x e (D.left e) (y (D.left e)) =
      D.readRight p x e (D.right e) (y (D.right e))) ∧
    reward (D.value p x) y = 𝔼 i, response Z p s (x i)

variable [DecidableEq B] [DecidableEq Q] [Fintype E] [Fintype Q]
    [∀ v, Fintype (Y v)] [∀ v, Nonempty (Y v)]

def cap (η : ℝ) (T : ℕ) (p : P.PK) (x : Fin n → Visible P w k) : ℝ :=
  upper (incidence D.left D.right (D.readLeft p x) (D.readRight p x)) (D.value p x) η T / T

theorem covers [NeZero T] (Z : Read P w k) (hd : Represents D Z)
    (η : ℝ) (he : 0 ≤ η) (p : P.PK) (s : Bits w) (x : Fin n → Visible P w k) :
    |𝔼 i, response Z p s (x i)| ≤ cap D η T p x := by
  have nt : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  obtain ⟨y, same, h⟩ := hd p s x
  rw [← h, cap, le_div_iff₀ (by positivity), mul_comm]
  exact table_upper _ _ _ _ _ _ _ he y same

end Local

section Whole

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    {k : ℕ}

abbrev Data (k n : ℕ) := Fin n → Untagged S z k

variable (J : (P z).PK → (Fin n → Visible (P z) (bits z) k) → ℝ)
    (v : (P z).PK → Data S z k n → C → Fin n → ℝ)
    (pick : (P z).PK → Data S z k n → Fin T → (Fin n → Bool) → C)

def cost : ℝ :=
  𝔼 a : PairTape S z, 𝔼 x : Data S z k n, 𝔼 s : Fin n → Bool,
    let p := publicKey S z a
    max 0 (J p (fun i ↦ ideal S z (x i) (s i)) - replay (v p x) (pick p x) s)

variable [NeZero n] [NeZero T]

theorem last (hv : ∀ p x c i, v p x c i ^ 2 ≤ 1) (r : ℝ) (hr : 0 < r) :
    law S z J 4 ≤ complexity C n r + cost S z J v pick := by
  rw [ideal_law]
  have point : ∀ a : PairTape S z, ∀ x : Data S z k n,
      let p := publicKey S z a
      (𝔼 s : Fin n → Bool, J p (fun i ↦ ideal S z (x i) (s i))) ≤
        complexity C n r + 𝔼 s, max 0 (J p (fun i ↦ ideal S z (x i) (s i)) -
          replay (v p x) (pick p x) s) := by
    intro a x
    let p := publicKey S z a
    let w := fun s : Fin n → Bool ↦ J p (fun i ↦ ideal S z (x i) (s i))
    let h := replay (v p x) (pick p x)
    have localBound : ∀ s, w s ≤ h s + max 0 (w s - h s) := fun s ↦ by
      linarith [le_max_right (0 : ℝ) (w s - h s)]
    have k' := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ localBound s)
    rw [Finset.expect_add_distrib] at k'
    exact k'.trans (add_le_add_left (replay_average (v p x) (hv p x) (pick p x) r hr) _)
  have h := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ point a x))
  simp only [Finset.expect_add_distrib, Fintype.expect_const] at h
  exact h

variable {B E Q : Type} {Y : B → Type}
    [Fintype B] [DecidableEq B] [DecidableEq Q] [Fintype E] [Fintype Q]
    [∀ v, Fintype (Y v)] [∀ v, Nonempty (Y v)]

theorem finite (D : Layout (P z) (bits z) k n B E Q Y)
    (Z : Read (P z) (bits z) k) (hd : Represents D Z)
    (η r : ℝ) (he : 0 ≤ η) (hr : 0 < r) (pad : PairTape S z)
    (hv : ∀ p x c i, v p x c i ^ 2 ≤ 1) :
    (𝔼 a, |𝔼 x, trueColumn S z Z a x|) ≤
      2 * (complexity C n r + cost S z (cap D η T) v pick +
        ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z (cap D η T) j l) +
      Real.sqrt (
        (𝔼 a, 𝔼 x, 𝔼 y, (fairColumn S z Z a x - fillColumn S z Z a pad x) *
          fairColumn S z Z a y) +
        (𝔼 a, 𝔼 x, 𝔼 y, (fillColumn S z Z a pad x - fairFill S z Z a pad x) *
          fairColumn S z Z a y)) := by
  refine (scalar S z Z (cap D η T) pad (covers D Z hd η he)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (last S z (cap D η T) v pick hv r hr) _) zero_le_two) _

end Whole

section Boolean

abbrev BitsRead (P : Suite) (w k : ℕ) :=
  P.PK → Bits w → P.PK → P.PK → P.PK → P.CT → Bits w → Bits k → Bool

variable {R : Suite} {w k : ℕ}

def scored (Z : BitsRead R w k) : Read R w k :=
  fun p s f m q c y ω ↦ if Z p s f m q c y ω then 1 else 0

theorem response_unit (Z : BitsRead R w k) (p : R.PK) (s : Bits w)
    (x : Visible R w k) : |response (scored Z) p s x| ≤ 1 := by
  let f := fun c y ↦ scored Z p s x.focus x.root x.tag c y x.tape
  have h : ∀ c y, 0 ≤ f c y ∧ f c y ≤ 1 := by
    intro c y
    unfold f scored
    split <;> norm_num
  have eh : |Experiment.contrast f x.boxes x.choices| ≤ 1 := by
    unfold Experiment.contrast
    have a := h x.boxes.1 x.choices.1
    have b := h x.boxes.1 x.choices.2
    have c := h x.boxes.2 x.choices.1
    have d := h x.boxes.2 x.choices.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold response
  rw [abs_mul]
  have unit : |if x.label then (-1 : ℝ) else 1| = 1 := by split <;> norm_num
  rw [unit, one_mul]
  exact eh

variable {B E Q : Type} {Y : B → Type}
    [Fintype B] [DecidableEq B] [DecidableEq Q] [Fintype E] [Fintype Q]
    [∀ v, Fintype (Y v)] [∀ v, Nonempty (Y v)]

def clipped (D : Layout R w k n B E Q Y) (η : ℝ) (T : ℕ)
    (p : R.PK) (x : Fin n → Visible R w k) : ℝ :=
  min 1 (cap D η T p x)

theorem clipped_cover [NeZero n] [NeZero T]
    (D : Layout R w k n B E Q Y) (Z : BitsRead R w k)
    (hd : Represents D (scored Z)) (η : ℝ) (he : 0 ≤ η) (p : R.PK) (s : Bits w)
    (x : Fin n → Visible R w k) :
    |𝔼 i, response (scored Z) p s (x i)| ≤ clipped D η T p x := by
  refine le_min ?_ (covers D _ hd η he p s x)
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ ↦ response_unit _ _ _ _)

theorem clipped_range [NeZero n] [NeZero T]
    (D : Layout R w k n B E Q Y) (Z : BitsRead R w k)
    (hd : Represents D (scored Z)) (η : ℝ) (he : 0 ≤ η) (p : R.PK)
    (x : Fin n → Visible R w k) :
    0 ≤ clipped D η T p x ∧ clipped D η T p x ≤ 1 := by
  exact ⟨(abs_nonneg _).trans (clipped_cover D Z hd η he p (fun _ ↦ false) x),
    min_le_left _ _⟩

abbrev Code (w : ℕ) := Bool × Bits w

theorem code_size (w : ℕ) :
    Real.log (Fintype.card (Code w)) = ((w : ℝ) + 1) * Real.log 2 := by
  simp only [Code, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  ring

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    (Z : BitsRead (P z) (bits z) k)

def trial (p : (P z).PK) (x : Data S z k n) (c : Code (bits z)) (i : Fin n) : ℝ :=
  response (scored Z) p c.2 (ideal S z (x i) c.1)

theorem trial_unit (p : (P z).PK) (x : Data S z k n) (c : Code (bits z)) (i : Fin n) :
    trial S z Z p x c i ^ 2 ≤ 1 := by
  have h : |trial S z Z p x c i| ≤ 1 := response_unit _ _ _ _
  rw [← sq_abs]
  nlinarith [abs_nonneg (trial S z Z p x c i)]

theorem boolean [NeZero n] [NeZero T]
    (D : Layout (P z) (bits z) k n B E Q Y) (hd : Represents D (scored Z))
    (pick : (P z).PK → Data S z k n → Fin T → (Fin n → Bool) → Code (bits z))
    (η r : ℝ) (he : 0 ≤ η) (hr : 0 < r) (pad : PairTape S z) :
    (𝔼 a, |𝔼 x, trueColumn S z (scored Z) a x|) ≤
      2 * ((((bits z : ℝ) + 1) * Real.log 2 + n * (r ^ 2 / 2)) / (r * n) +
        cost S z (clipped D η T) (trial S z Z) pick +
        ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z (clipped D η T) j l) +
      Real.sqrt (
        (𝔼 a, 𝔼 x, 𝔼 y, (fairColumn S z (scored Z) a x - fillColumn S z (scored Z) a pad x) *
          fairColumn S z (scored Z) a y) +
        (𝔼 a, 𝔼 x, 𝔼 y, (fillColumn S z (scored Z) a pad x - fairFill S z (scored Z) a pad x) *
          fairColumn S z (scored Z) a y)) := by
  refine (scalar S z (scored Z) (clipped D η T) pad (clipped_cover D Z hd η he)).trans ?_
  have h := last S z (clipped D η T) (trial S z Z) pick (trial_unit S z Z) r hr
  rw [complexity, code_size] at h
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left h _) zero_le_two) _

end Boolean

end

end BeeKEM.Research.FreshProbability

#print axioms BeeKEM.Research.FreshProbability.finite
#print axioms BeeKEM.Research.FreshProbability.clipped_range
#print axioms BeeKEM.Research.FreshProbability.boolean
