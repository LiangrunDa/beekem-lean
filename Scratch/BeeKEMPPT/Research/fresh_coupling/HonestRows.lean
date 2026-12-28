import Proofs.BeeKEM.PPT.Scalar.Observation
import Proofs.BeeKEM.PPT.Scalar.Replay
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.HonestRows

open Proofs.BeeKEM Proofs.BeeKEM.Security
open ScalarTransfer ScalarTransfer.Record IdealSecret Finset
open scoped BigOperators Classical

noncomputable section

variable {P : Suite} {b c l : ℕ} {I : Type} [Fintype I]
  (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
  (coin : Bits c → P.Coins) (obs : Observe P)

abbrev Row (l c : ℕ) := Bits l × Bits l × Bits c

def signed (r : Row l c) (m q : Bits l) (u : Bits b) (B : Bool) : ℝ :=
  let a := pair r.1
  let f := pair r.2.1
  let root := pair m
  let other := pair q
  let ct := P.enc (P.share a.1 f.2) root.2 (coin r.2.2)
  let t := if B then P.share other.1 root.2 else e.symm u
  (if B then 1 else -1) * (2 * obs a f.1 root.1 other.1 ct t - 1)

theorem signed_trial (r : Row l c) (m q : Bits l) :
    (𝔼 u, 𝔼 B, signed e pair coin obs r m q u B) =
      trial e coin obs (pair r.1) (pair r.2.1) (pair m) (pair q) r.2.2 := by
  have bit (x y : ℝ) :
      (𝔼 B : Bool, ((if B then 1 else -1) * (2 * (if B then x else y) - 1))) = x - y := by
    rw [Fintype.expect_eq_sum_div_card, show (univ : Finset Bool) = {true,false} by decide]
    simp
    ring
  unfold trial
  dsimp only [signed]
  rw [← Fintype.expect_const (ι := Bits b)
    (obs (pair r.1) (pair r.2.1).1 (pair m).1 (pair q).1 _ (P.share (pair q).1 (pair m).2))]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun u _ ↦ ?_
  simp_rw [apply_ite]
  exact bit _ _

theorem marginal {A : Type} [Fintype A] [Nonempty A] (i : I) (f : A → ℝ) :
    (𝔼 r : I → A, f (r i)) = 𝔼 a, f a := by
  have h := Original.redraw (fun r : I → A ↦ r i)
    (fun r a ↦ Function.update r i a)
    (fun r a ↦ Function.update_self _ _ _)
    (fun r ↦ Function.update_eq_self _ _)
    (fun r a b ↦ Function.update_idem _ _ _) (fun r ↦ f (r i))
  simpa only [Function.update_self, Fintype.expect_const] using h

theorem mix {A J : Type} [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
    (f : A → ℝ) :
    (𝔼 r : J → A, 𝔼 i : J, f (r i)) = 𝔼 a, f a := by
  rw [expect_comm]
  simp only [marginal, Fintype.expect_const]

theorem row_mean :
    (𝔼 m, 𝔼 r : Row l c, 𝔼 q, 𝔼 u, 𝔼 B, signed e pair coin obs r m q u B) =
      oneMean e pair coin obs := by
  simp_rw [signed_trial]
  rw [expect_comm]
  rw [uniform_product]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [uniform_product]
  refine expect_congr rfl fun f _ ↦ ?_
  rw [expect_comm]
  refine expect_congr rfl fun m _ ↦ ?_
  rw [expect_comm]

theorem repeated (I : Type) [Fintype I] [Nonempty I] :
    (𝔼 m, 𝔼 r : I → Row l c, 𝔼 q, 𝔼 u, 𝔼 B, 𝔼 i,
       signed e pair coin obs (r i) m q u B) =
      oneMean e pair coin obs := by
  refine Eq.trans ?_ (row_mean e pair coin obs)
  refine expect_congr rfl fun m _ ↦ ?_
  refine Eq.trans ?_ (mix (J := I) (fun a ↦
    𝔼 q, 𝔼 u, 𝔼 B, signed e pair coin obs a m q u B))
  refine expect_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun q _ ↦ ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun u _ ↦ ?_
  exact expect_comm _ _ _

theorem independent (I : Type) [Fintype I] [Nonempty I]
    {U : Type} [Fintype U] [Nonempty U] (read : U → Observe P) :
    (𝔼 ω : I → U, 𝔼 m, 𝔼 r : I → Row l c, 𝔼 q, 𝔼 u, 𝔼 B, 𝔼 i,
       signed e pair coin (read (ω i)) (r i) m q u B) =
      𝔼 v, oneMean e pair coin (read v) := by
  simp_rw [← repeated e pair coin (read _) I]
  rw [expect_comm, expect_comm (f := fun v m ↦ 𝔼 r : I → Row l c, 𝔼 q, 𝔼 u,
    𝔼 B, 𝔼 i, signed e pair coin (read v) (r i) m q u B)]
  refine expect_congr rfl fun m _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun q _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun u _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun B _ ↦ ?_
  conv_lhs => rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun i _ ↦ ?_
  exact marginal i (fun v ↦ signed e pair coin (read v) (r i) m q u B)

theorem collision {Y : Type} [Fintype Y] (lbl : Y → I) (f : Y → ℝ) :
    (∑ i, (𝔼 y, if lbl y = i then f y else 0) ^ 2) =
      𝔼 y, 𝔼 z, if lbl y = lbl z then f y * f z else 0 := by
  simp_rw [sq, Fintype.expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun y _ ↦ expect_congr rfl fun z _ ↦ ?_
  simp [ite_mul]

abbrev Challenge (l b : ℕ) := Bits l × Bits b × Bool

def sign (B : Bool) : ℝ := if B then 1 else -1

def actual (m : Bits l) (x : Challenge l b) : P.PK × P.DK :=
  ((pair x.1).1, if x.2.2 then P.share (pair x.1).1 (pair m).2 else e.symm x.2.1)

def reference (p : P.PK) (x : Challenge l b) : P.PK × P.DK :=
  ((pair x.1).1, if x.2.2 then P.share p (pair x.1).2 else e.symm x.2.1)

theorem same_key (K : Keys P) (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (m : Bits l) (x : Challenge l b) :
    reference e pair (pair m).1 x = actual e pair m x := by
  have h := K.symmetry (pair m).1 (pair x.1).1
  rw [hp, hp] at h
  simp only [actual, reference, h]

abbrev Read (P : Suite) (I : Type) := P.PK → P.PK × P.DK → I × ℝ

def probe (a : Read P I) (p : P.PK) (y : P.PK × P.DK) : ℝ :=
  𝔼 x : Challenge l b,
    if (a p y).1 = (a p (reference e pair p x)).1
    then (a p y).2 * (sign x.2.2 * (a p (reference e pair p x)).2)
    else 0

theorem two_arms (m : Bits l) (f : P.PK × P.DK → ℝ) :
    2 * (𝔼 x : Challenge l b, sign x.2.2 * f (actual e pair m x)) =
      (𝔼 q, f ((pair q).1, P.share (pair q).1 (pair m).2)) -
      𝔼 q, 𝔼 u, f ((pair q).1, e.symm u) := by
  rw [uniform_product, mul_expect, ← expect_sub_distrib]
  refine expect_congr rfl fun q _ ↦ ?_
  rw [uniform_product, mul_expect, ← Fintype.expect_const (ι := Bits b)
    (f ((pair q).1, P.share (pair q).1 (pair m).2)), ← expect_sub_distrib]
  refine expect_congr rfl fun u _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, show (univ : Finset Bool) = {true,false} by decide]
  simp [sign, actual]
  ring

theorem calibrated (K : Keys P) (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (m : Bits l) (a : Read P I) :
    let A := fun x ↦ a (pair m).1 (actual e pair m x)
    2 * (∑ i, (𝔼 x, if (A x).1 = i then sign x.2.2 * (A x).2 else 0) ^ 2) =
      (𝔼 q, probe e pair a (pair m).1 ((pair q).1, P.share (pair q).1 (pair m).2)) -
      𝔼 q, 𝔼 u, probe e pair a (pair m).1 ((pair q).1, e.symm u) := by
  intro A
  rw [collision (fun x ↦ (A x).1) (fun x ↦ sign x.2.2 * (A x).2),
      ← two_arms e pair m (probe e pair a (pair m).1)]
  congr 1
  refine expect_congr rfl fun x _ ↦ ?_
  rw [probe, mul_expect]
  refine expect_congr rfl fun z _ ↦ ?_
  rw [same_key e pair K hp]
  change (if (A x).1 = (A z).1 then _ else _) =
    sign x.2.2 * (if (A x).1 = (A z).1 then (A x).2 * (sign z.2.2 * (A z).2) else 0)
  split <;> ring

abbrev Side (P : Suite) :=
  ((P.PK × P.SK) × P.PK) ⊕ (P.PK × P.PK × P.CT)

structure Old (P : Suite) where
  a : P.PK × P.SK
  f : P.PK × P.SK
  ξ : P.Coins
  fresh : P.DK

def original (o : Old P) (s : P.SK) := P.enc (P.share o.a.1 o.f.2) s o.ξ

def shifted (o : Old P) (s : P.SK) := P.enc o.fresh s o.ξ

def boxSide (p q : P.PK) (c : P.CT) : Side P := Sum.inr (p, q, c)

def view (o : Old P) (right : Bool) (c : P.CT) : Side P :=
  if right then boxSide o.a.1 o.f.1 c else Sum.inl (o.a, o.f.1)

variable {n : ℕ}

def visible (w : Fin n → Old P) (right : Fin n → Bool) (s t : P.SK)
    (k : ℕ) (i : Fin n) : Side P :=
  view (w i) (right i) (if i.val < k then shifted (w i) t else original (w i) s)

def energy (m : Bits l) (a : Read P I) : ℝ :=
  let A := fun x ↦ a (pair m).1 (actual e pair m x)
  2 * (∑ i, (𝔼 x, if (A x).1 = i then sign x.2.2 * (A x).2 else 0) ^ 2)

def rootGap (m : Bits l) (a : Read P I) : ℝ :=
  (𝔼 q, probe e pair a (pair m).1 ((pair q).1, P.share (pair q).1 (pair m).2)) -
    𝔼 q, 𝔼 u, probe e pair a (pair m).1 ((pair q).1, e.symm u)

def price (m : Bits l) (a : (Fin n → Side P) → Read P I)
    (k : Fin n) (other : ∀ j : Fin n, j ≠ k → Side P)
    (p q : P.PK) (c : P.CT) : ℝ :=
  energy e pair m (a fun j ↦ if h : j = k then boxSide p q c else other j h)

def outside (w : Fin n → Old P) (right : Fin n → Bool) (s t : P.SK)
    (k : Fin n) (j : Fin n) (_ : j ≠ k) : Side P :=
  visible w right s t k j

def bill (m : Bits l) (a : (Fin n → Side P) → Read P I) (w : Fin n → Old P)
    (right : Fin n → Bool) (t : P.SK) (k : Fin n) (c : P.CT) : ℝ :=
  if right k then
    price e pair m a k (outside w right (pair m).2 t k) (w k).a.1 (w k).f.1 c
  else 0

theorem single (m : Bits l) (a : (Fin n → Side P) → Read P I) (w : Fin n → Old P)
    (right : Fin n → Bool) (t : P.SK) (k : Fin n) :
    energy e pair m (a (visible w right (pair m).2 t k)) -
      energy e pair m (a (visible w right (pair m).2 t (k.val+1))) =
      bill e pair m a w right t k (original (w k) (pair m).2) -
        bill e pair m a w right t k (shifted (w k) t) := by
  have other (j : Fin n) (h : j ≠ k) :
      visible w right (pair m).2 t (k.val+1) j = visible w right (pair m).2 t k j := by
    have hn : j.val ≠ k.val := fun he ↦ h (Fin.ext he)
    simp only [visible, show j.val < k.val + 1 ↔ j.val < k.val by omega]
  by_cases hk : right k = true
  · have ha : visible w right (pair m).2 t k =
        fun j ↦ if h : j = k then boxSide (w k).a.1 (w k).f.1 (original (w k) (pair m).2)
          else outside w right (pair m).2 t k j h := by
      funext j
      by_cases h : j = k
      · subst j
        simp [visible, view, hk]
      · simp [h, outside]
    have hb : visible w right (pair m).2 t (k.val+1) =
        fun j ↦ if h : j = k then boxSide (w k).a.1 (w k).f.1 (shifted (w k) t)
          else outside w right (pair m).2 t k j h := by
      funext j
      by_cases h : j = k
      · subst j
        simp [visible, view, hk]
      · simp [h, outside, other j h]
    rw [ha, hb]
    simp [bill, hk, price]
  · have he : visible w right (pair m).2 t (k.val+1) = visible w right (pair m).2 t k := by
      funext j
      by_cases h : j = k
      · subst j
        simp [visible, view, hk]
      · exact other j h
    simp [he, bill, hk]

def finalView (w : Fin n → Old P) (right : Fin n → Bool) (t : P.SK) (j : Fin n) :=
  view (w j) (right j) (shifted (w j) t)

theorem rows_calibrated (K : Keys P) (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (m : Bits l) (a : (Fin n → Side P) → Read P I) (w : Fin n → Old P)
    (right : Fin n → Bool) (t : P.SK) :
    energy e pair m (a (visible w right (pair m).2 t 0)) =
      (∑ k, (bill e pair m a w right t k (original (w k) (pair m).2) -
        bill e pair m a w right t k (shifted (w k) (pair m).2))) +
      (∑ k, (bill e pair m a w right t k (shifted (w k) (pair m).2) -
        bill e pair m a w right t k (shifted (w k) t))) +
      rootGap e pair m (a (finalView w right t)) := by
  let z (k : ℕ) := energy e pair m (a (visible w right (pair m).2 t k))
  have hend : z n = rootGap e pair m (a (finalView w right t)) := by
    have hv : visible w right (pair m).2 t n = finalView w right t := by
      funext j
      simp [visible, finalView, j.isLt]
    dsimp only [z]
    rw [hv]
    exact calibrated e pair K hp m _
  rw [← hend, ← sum_add_distrib]
  have hi (k : Fin n) :
      (bill e pair m a w right t k (original (w k) (pair m).2) -
        bill e pair m a w right t k (shifted (w k) (pair m).2)) +
      (bill e pair m a w right t k (shifted (w k) (pair m).2) -
        bill e pair m a w right t k (shifted (w k) t)) = z k - z (k.val+1) := by
    rw [sub_add_sub_cancel]
    exact (single e pair m a w right t k).symm
  rw [sum_congr rfl (fun k _ ↦ hi k), Fin.sum_univ_eq_sum_range (fun i ↦ z i - z (i+1)),
    sum_range_sub', sub_add_cancel]

end
end BeeKEMResearch.HonestRows

#print axioms BeeKEMResearch.HonestRows.repeated
#print axioms BeeKEMResearch.HonestRows.collision
#print axioms BeeKEMResearch.HonestRows.calibrated
#print axioms BeeKEMResearch.HonestRows.rows_calibrated
#print axioms BeeKEMResearch.HonestRows.independent
