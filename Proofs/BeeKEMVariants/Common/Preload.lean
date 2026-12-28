module

public import Proofs.BeeKEM.Security.IdealSecret
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Preload

open Finset Proofs.BeeKEM.Security.IdealSecret
open scoped BigOperators

variable {E I W R : Type}

inductive Tree (E W R : Type) where
  | leaf (result : R)
  | ask (event : E) (next : W → Tree E W R)

namespace Tree

def run : Tree E W R → (E → W) → R
  | .leaf r, _ => r
  | .ask e next, f => (next (f e)).run f

def average [Fintype W] : Tree E W R → (R → ℝ) → ℝ
  | .leaf r, score => score r
  | .ask _ next, score => 𝔼 w, (next w).average score

def Fresh : Tree E W R → (E → I) → Set I → Prop
  | .leaf _, _, _ => True
  | .ask e next, key, seen =>
    key e ∉ seen ∧ ∀ w, (next w).Fresh key (insert (key e) seen)

theorem run_agree {t : Tree E W R} {key : E → I} {seen : Set I}
    (h : t.Fresh key seen) (f g : I → W) (agree : ∀ i, i ∉ seen → f i = g i) :
    t.run (f ∘ key) = t.run (g ∘ key) := by
  induction t generalizing seen with
  | leaf => rfl
  | ask e next ih =>
    simp only [Fresh] at h
    simp only [run, Function.comp_apply, agree (key e) h.1]
    exact ih _ (h.2 _) fun i hi ↦ agree i (fun hm ↦ hi (Set.mem_insert_of_mem _ hm))

section Table

variable [DecidableEq I] [Fintype I] [Fintype W] [Nonempty W]

private def draw (i : I) : ((I → W) × W) ≃ (W × (I → W)) where
  toFun p := (p.1 i, Function.update p.1 i p.2)
  invFun p := (Function.update p.2 i p.1, p.2 i)
  left_inv := by
    rintro ⟨f, w⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [h]
    · simp
  right_inv := by
    rintro ⟨w, f⟩
    apply Prod.ext
    · simp
    · funext j
      by_cases h : j = i <;> simp [h]

private theorem redraw (e : E) (next : W → Tree E W R) (key : E → I) {seen : Set I}
    (h : ∀ w, (next w).Fresh key (insert (key e) seen)) (score : R → ℝ) :
    (𝔼 f : I → W, score ((ask e next).run (f ∘ key))) =
      𝔼 w, 𝔼 f : I → W, score ((next w).run (f ∘ key)) := by
  have pair {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
      (𝔼 x, g x) = 𝔼 a, 𝔼 b, g (a, b) := by
    simpa using Finset.expect_product Finset.univ Finset.univ g
  have law := Fintype.expect_equiv (draw (W := W) (key e))
    (fun p ↦ score ((ask e next).run (p.1 ∘ key)))
    (fun p ↦ score ((next p.1).run (p.2 ∘ key))) (by
      rintro ⟨f, w⟩
      change score ((next (f (key e))).run (f ∘ key)) =
        score ((next (f (key e))).run (Function.update f (key e) w ∘ key))
      apply congrArg score
      refine run_agree (h _) _ _ ?_
      intro i hi
      have ne : i ≠ key e := fun heq ↦ hi (Set.mem_insert_iff.mpr (.inl heq))
      exact (Function.update_of_ne ne w f).symm)
  simpa only [pair, Fintype.expect_const] using law

theorem table_eq_average (t : Tree E W R) (key : E → I) {seen : Set I}
    (h : t.Fresh key seen) (score : R → ℝ) :
    (𝔼 f : I → W, score (t.run (f ∘ key))) = t.average score := by
  induction t generalizing seen with
  | leaf r => simp only [run, average, Fintype.expect_const]
  | ask e next ih =>
    simp only [Fresh] at h
    rw [redraw e next key h.2 score, average]
    exact expect_congr rfl fun w _ ↦ ih w (h.2 w)

end Table

variable {Q : ℕ}

def Chronological : Tree (I × Fin Q) W R → ℕ → Prop
  | .leaf _, _ => True
  | .ask e next, lo =>
    lo ≤ e.2.val ∧ ∀ w, (next w).Chronological (e.2.val + 1)

theorem clock_fresh {t : Tree (I × Fin Q) W R} {lo : ℕ} {seen : Set (Fin Q)}
    (h : t.Chronological lo) (bound : ∀ i ∈ seen, i.val < lo) :
    t.Fresh Prod.snd seen := by
  induction t generalizing lo seen with
  | leaf => trivial
  | ask e next ih =>
    simp only [Chronological] at h
    refine ⟨fun hi ↦ (Nat.not_lt_of_le h.1) (bound _ hi), fun w ↦ ih w (h.2 w) ?_⟩
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_le ((bound i hi).le.trans h.1)

end Tree

variable {N Q n : ℕ}

theorem preload_eq [Fintype W] [Nonempty W] (t : Tree (Fin N × Fin Q) W R)
    (fresh : t.Fresh Prod.fst ∅) (clock : t.Chronological 0) (score : R → ℝ) :
    (𝔼 f : Fin N → W, score (t.run (f ∘ Prod.fst))) =
      𝔼 g : Fin Q → W, score (t.run (g ∘ Prod.snd)) := by
  have h : t.Fresh Prod.snd ∅ := Tree.clock_fresh clock (by simp)
  exact (t.table_eq_average _ fresh score).trans (t.table_eq_average _ h score).symm

theorem preload_bits (t : Tree (Fin N × Fin Q) (Bits n) R)
    (fresh : t.Fresh Prod.fst ∅) (clock : t.Chronological 0) (score : R → ℝ) :
    (𝔼 f : Fin N → Bits n, score (t.run (f ∘ Prod.fst))) =
      𝔼 g : Fin Q → Bits n, score (t.run (g ∘ Prod.snd)) :=
  preload_eq t fresh clock score

end BeeKEMVariants.Preload
