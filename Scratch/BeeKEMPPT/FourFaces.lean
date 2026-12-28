import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.FourFaces

open Finset
noncomputable section

variable {X E L : Type} (hit : E → X → Bool) (H : X → ℝ) (C : L → X → ℝ) (w : E → ℝ)

def part (s : Finset X) (e : E) : Finset X := s.filter (fun x => hit e x)

def rest (s : Finset X) (e : E) : Finset X := s.filter (fun x => ¬ hit e x)

def value (s : Finset X) (e : E) : ℝ := ∑ x ∈ part hit s e, H x

def Stable (τ η : ℝ) (s : Finset X) (e : E) : Prop :=
  (part hit s e).Nonempty →
    τ * w e < value hit H s e ∧ ∀ l, value hit (C l) s e ≤ η * w e

abbrev Log (E L : Type) := List (E × Option L)

def charges : Log E L → Finset X → ℝ
  | [], _ => 0
  | (e, l) :: q, s =>
    (match l with
     | none => 0
     | some a => value hit (C a) s e) + charges q (rest hit s e)

def left : Log E L → Finset X → Finset X
  | [], s => s
  | (e, _) :: q, s => left q (rest hit s e)

theorem split (s : Finset X) (e : E) :
    ∑ x ∈ s, H x = value hit H s e + ∑ x ∈ rest hit s e, H x :=
  (sum_filter_add_sum_filter_not s (fun x => hit e x = true) H).symm

theorem mem_left {x : X} (q : Log E L) (s : Finset X) :
    x ∈ left hit q s ↔ x ∈ s ∧ ∀ e ∈ q.map Prod.fst, hit e x = false := by
  induction q generalizing s with
  | nil => simp [left]
  | cons z q ih =>
    rcases z with ⟨e,l⟩
    rw [left, ih]
    simp [rest, and_assoc]

def atFirst : Log E L → X → ℝ
  | [], _ => 0
  | (e,l) :: q, x =>
    if hit e x then (match l with | none => 0 | some a => C a x)
    else atFirst q x

theorem charges_cons (q : Log E L) (s : Finset X) (e : E) (l : Option L) :
    charges hit C ((e,l)::q) s =
      (match l with | none => 0 | some a => value hit (C a) s e) +
       charges hit C q (rest hit s e) := by cases l <;> rfl

theorem charges_eq (q : Log E L) (s : Finset X) :
    charges hit C q s = ∑ x ∈ s, atFirst hit C q x := by
  induction q generalizing s with
  | nil => simp [charges, atFirst]
  | cons z q ih =>
    rcases z with ⟨e,l⟩
    rw [charges_cons, ih, split hit (atFirst hit C ((e,l)::q)) s e]
    congr 1
    · cases l with
      | none =>
        exact (sum_eq_zero fun x hx => by
          simp [atFirst, (mem_filter.mp hx).2]).symm
      | some a =>
        exact sum_congr rfl fun x hx => by simp [atFirst, (mem_filter.mp hx).2]
    · cases l <;> exact sum_congr rfl fun x hx => by simp [atFirst, (mem_filter.mp hx).2]

variable {τ η : ℝ}

theorem remove_one (s : Finset X) (e : E)
    (bd : value hit H s e ≤ w e) (pos : 0 ≤ w e)
    (ht : 0 ≤ τ) (he : 0 ≤ η) (bad : ¬ Stable hit H C w τ η s e) :
    ∃ l : Option L, η * value hit H s e ≤ η * (τ * w e) +
      (match l with | none => 0 | some a => value hit (C a) s e) := by
  classical
  by_cases low : value hit H s e ≤ τ * w e
  · exact ⟨none, by simpa using mul_le_mul_of_nonneg_left low he⟩
  have htest : ¬ ∀ a, value hit (C a) s e ≤ η * w e :=
    fun good => bad (fun _ => ⟨lt_of_not_ge low, good⟩)
  obtain ⟨a,fail⟩ := not_forall.mp htest
  refine ⟨some a, ?_⟩
  exact (mul_le_mul_of_nonneg_left bd he).trans ((lt_of_not_ge fail).le.trans
    (le_add_of_nonneg_left (mul_nonneg he (mul_nonneg ht pos))))

theorem record (A : Finset E) (s : Finset X)
    (bd : ∀ (t : Finset X) e, value hit H t e ≤ w e) (pos : ∀ e, 0 ≤ w e)
    (ht : 0 ≤ τ) (he : 0 ≤ η) :
    ∃ q : Log E L, (q.map Prod.fst).Nodup ∧
      (∀ e ∈ q.map Prod.fst, e ∈ A) ∧
      (∀ e ∈ A, Stable hit H C w τ η (left hit q s) e) ∧
      η * (∑ x ∈ s, H x) ≤ η * (∑ x ∈ left hit q s, H x) +
        η * (τ * ∑ e ∈ A, w e) + charges hit C q s := by
  classical
  induction A using Finset.strongInductionOn generalizing s with
  | _ A ih =>
    by_cases stable : ∀ e ∈ A, Stable hit H C w τ η s e
    · refine ⟨[], by simp, by simp, by simpa [left] using stable, ?_⟩
      simp only [left, charges, add_zero]
      exact le_add_of_nonneg_right
        (mul_nonneg he (mul_nonneg ht (sum_nonneg fun e _ => pos e)))
    obtain ⟨e,n⟩ := not_forall.mp stable
    obtain ⟨mem,bad⟩ := Classical.not_imp.mp n
    obtain ⟨l,paid⟩ := remove_one hit H C w s e (bd s e) (pos e) ht he bad
    obtain ⟨q,nd,sub,done,recpay⟩ :=
      ih (A.erase e) (erase_ssubset mem) (rest hit s e)
    refine ⟨(e,l)::q, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun h => (mem_erase.mp (sub e h)).1 rfl, nd⟩
    · intro d hd
      rcases List.mem_cons.mp hd with same | later
      · exact (show d = e from same).symm ▸ mem
      exact (mem_erase.mp (sub d later)).2
    · intro d hd
      by_cases eq : d = e
      · subst d
        intro non
        obtain ⟨x,hx⟩ := non
        obtain ⟨rem,yes⟩ := mem_filter.mp hx
        exact False.elim ((mem_filter.mp (mem_left hit q (rest hit s e) |>.mp rem).1).2 yes)
      exact done d (mem_erase.mpr ⟨eq,hd⟩)
    · rw [left, split hit H s e, ← sum_erase_add A w mem, charges_cons]
      linarith only [paid,recpay]

theorem peel [Fintype E] (s : Finset X)
    (bd : ∀ (t : Finset X) e, value hit H t e ≤ w e) (pos : ∀ e, 0 ≤ w e)
    (ht : 0 ≤ τ) (he : 0 < η) {b : ℝ}
    (cap : ∀ q : Log E L, (q.map Prod.fst).Nodup → (∑ x ∈ s, atFirst hit C q x) ≤ b) :
    ∃ q : Log E L, (q.map Prod.fst).Nodup ∧
      (∀ e, Stable hit H C w τ η (left hit q s) e) ∧
      (∑ x ∈ s, H x) ≤ (∑ x ∈ left hit q s, H x) + τ * (∑ e, w e) + b / η := by
  obtain ⟨q,nd,_,good,pay⟩ := record hit H C w univ s bd pos ht he.le
  refine ⟨q,nd,fun e => good e (mem_univ _),?_⟩
  rw [charges_eq] at pay
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_add, mul_add, mul_div_cancel₀ _ he.ne']
  exact pay.trans (add_le_add_right (cap q nd) _)

def first (p : E → Bool) : Log E L → ℕ × Option L
  | [] => (0, none)
  | (e,l)::q => if p e then (0,l) else ((first p q).1+1,(first p q).2)

theorem first_cons (p : E → Bool) (q : Log E L) (e : E) (l : Option L) :
    first p ((e,l)::q) =
      if p e then (0,l) else ((first p q).1+1,(first p q).2) := rfl

theorem first_or (p r : E → Bool) (q : Log E L) :
    first (fun e => p e || r e) q =
      if (first p q).1 ≤ (first r q).1 then first p q else first r q := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rcases z with ⟨e,l⟩
    simp only [first_cons, ih]
    by_cases hp : p e = true
    · simp [hp]
    have hp' : p e = false := Bool.eq_false_iff.mpr hp
    by_cases hr : r e = true
    · simp [hp',hr]
    have hr' : r e = false := Bool.eq_false_iff.mpr hr
    by_cases hh : (first p q).1 ≤ (first r q).1 <;> simp [hp', hr', hh]

def payout (x : X) : Option L → ℝ
  | none => 0
  | some a => C a x

theorem atFirst_eq (q : Log E L) (x : X) :
    atFirst hit C q x = payout C x (first (fun e => hit e x) q).2 := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    rcases z with ⟨e,l⟩
    cases l <;> cases he : hit e x <;> simp [atFirst, first_cons, he, ih, payout]

section TwoSides
variable {I J : Type} (l : I → ℕ × Option L) (r : J → ℕ × Option L)

def lhs (a : L) (i : I) (j : J) : Prop :=
  (l i).2 = some a ∧ (l i).1 ≤ (r j).1

def rhs (a : L) (i : I) (j : J) : Prop :=
  (r j).2 = some a ∧ (r j).1 < (l i).1

def Chain (A : I → J → Prop) : Prop :=
  ∀ i k, (∀ j, A i j → A k j) ∨ (∀ j, A k j → A i j)

theorem lhs_chain (a : L) : Chain (lhs l r a) := by
  intro i k
  by_cases hi : (l i).2 = some a
  · by_cases hk : (l k).2 = some a
    · rcases le_total (l i).1 (l k).1 with ik|ki
      · exact Or.inr (fun _ h => ⟨hi, ik.trans h.2⟩)
      · exact Or.inl (fun _ h => ⟨hk, ki.trans h.2⟩)
    exact Or.inr (fun _ h => (hk h.1).elim)
  exact Or.inl (fun _ h => (hi h.1).elim)

theorem rhs_chain (a : L) : Chain (rhs l r a) := by
  intro i k
  rcases le_total (l i).1 (l k).1 with ik | ki
  · exact Or.inl (fun _ h => ⟨h.1,h.2.trans_le ik⟩)
  exact Or.inr (fun _ h => ⟨h.1,h.2.trans_le ki⟩)

open scoped Classical

theorem payout_sum [Fintype L] (x : X) (a : Option L) :
    payout C x a = ∑ b, if a = some b then C b x else 0 := by
  cases a with
  | none => simp [payout]
  | some b => simp [payout]

variable [Fintype I] [Fintype J]

def cut (A : I → J → Prop) (M : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, if A i j then M i j else 0

def tagged (q : Log E L) (a : L) (x : X) : ℝ :=
  if (first (fun e => hit e x) q).2 = some a then C a x else 0

theorem split_tag [Fintype L] (q : Log E L) (s : Finset X) :
    (∑ x ∈ s, atFirst hit C q x) = ∑ a, ∑ x ∈ s, tagged hit C q a x := by
  simp only [atFirst_eq, payout_sum, tagged]
  exact sum_comm

variable (point : I → J → X) (P : I → E → Bool) (R : J → E → Bool)

theorem two_cuts (q : Log E L) (a : L)
    (factor : ∀ i j e, hit e (point i j) = (P i e || R j e)) :
    (∑ i, ∑ j, tagged hit C q a (point i j)) =
      cut (lhs (fun i => first (P i) q) (fun j => first (R j) q) a)
        (fun i j => C a (point i j)) +
      cut (rhs (fun i => first (P i) q) (fun j => first (R j) q) a)
        (fun i j => C a (point i j)) := by
  unfold cut
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold tagged
  rw [funext (factor i j), first_or]
  by_cases u : (first (P i) q).1 ≤ (first (R j) q).1
  · simp [lhs, rhs, u, not_lt.mpr u]
  simp [lhs, rhs,u,lt_of_not_ge u]

theorem charge_le (q : Log E L) (a : L)
    (factor : ∀ i j e, hit e (point i j) = (P i e || R j e))
    {b : ℝ} (limit : ∀ A : I → J → Prop, Chain A →
      cut A (fun i j => C a (point i j)) ≤ b) :
    (∑ i, ∑ j, tagged hit C q a (point i j)) ≤ 2 * b := by
  rw [two_cuts hit C point P R q a factor, two_mul]
  exact add_le_add (limit _ (lhs_chain _ _ _)) (limit _ (rhs_chain _ _ _))

end TwoSides

theorem simultaneous {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    [Fintype E] [Fintype L] (s : Finset X)
    (bd : ∀ (t : Finset X) e, value hit H t e ≤ w e) (pos : ∀ e, 0 ≤ w e)
    (ht : 0 ≤ τ) (he : 0 < η)
    (point : L → Ω → I → J → X)
    (P : L → Ω → I → E → Bool) (R : L → Ω → J → E → Bool)
    (expand : ∀ a (g : X → ℝ), (∑ x ∈ s, g x) =
      ∑ ω, ∑ i, ∑ j, g (point a ω i j))
    (factor : ∀ a ω i j e, hit e (point a ω i j) = (P a ω i e || R a ω j e))
    (b : L → Ω → ℝ) (limit : ∀ a ω (A : I → J → Prop), Chain A →
      cut A (fun i j => C a (point a ω i j)) ≤ b a ω) :
    ∃ q : Log E L, (q.map Prod.fst).Nodup ∧
      (∀ e, Stable hit H C w τ η (left hit q s) e) ∧
      (∑ x ∈ s, H x) ≤ (∑ x ∈ left hit q s, H x) + τ * (∑ e, w e) +
        (∑ a, ∑ ω, 2 * b a ω) / η := by
  apply peel hit H C w s bd pos ht he
  intro q _
  rw [split_tag]
  refine sum_le_sum fun a _ => ?_
  rw [expand a]
  exact sum_le_sum fun ω _ =>
    charge_le hit C (point a ω) (P a ω) (R a ω) q a (factor a ω) (limit a ω)

end
end BeeKEM.FourFaces
