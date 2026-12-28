import Scratch.BeeKEMPPT.Research.matrix.FacetBudget

namespace Proofs.BeeKEM.Security.Facet
open Matrix Finset

structure Row (I : Type*) where
  a : I → ℤ
  b : ℤ

structure Table (I : Type*) where
  M : Matrix I I ℤ
  b : I → ℤ
  free : Finset I

variable {I : Type*} [Fintype I] [DecidableEq I] {B : ℚ} {u : I → ℚ}

namespace Table

def initial (I : Type*) [Fintype I] [DecidableEq I] : Table I := ⟨1, 0, univ⟩

def delta (t : Table I) (u : I → ℚ) (i : I) :=
  if i ∈ t.free then 0 else (t.b i : ℚ) - eval (t.M i) u

def propose (t : Table I) (u : I → ℚ) := u + solve t.M (t.delta u)

def put (t : Table I) (i : I) (r : Row I) : Table I :=
  ⟨t.M.updateRow i r.a, Function.update t.b i r.b, t.free.erase i⟩

structure Valid (t : Table I) (u : I → ℚ) (B : ℚ) : Prop where
  det : t.M.det ≠ 0
  entries : Bounded t.M B
  residual : ∀ i ∉ t.free, |eval (t.M i) u - t.b i| ≤ tol I B t.free.card

theorem valid_initial (hB : 1 ≤ B) (u : I → ℚ) : (initial I).Valid u B where
  det := by simp [initial]
  entries := by
    intro i j
    by_cases h : i = j
    · simpa [initial, Matrix.one_apply, h] using hB
    · simpa [initial, Matrix.one_apply, h] using (zero_le_one.trans hB)
  residual := by simp [initial]

theorem propose_initial (u : I → ℚ) : (initial I).propose u = u := by
  have h : (initial I).delta u = 0 := by funext i; simp [initial, delta]
  rw [propose, h, solve, map_zero, smul_zero, add_zero]

variable {t : Table I}

theorem Valid.agree (ht : t.Valid u B) (i : I) (hi : i ∉ t.free) :
    eval (t.M i) (t.propose u) = t.b i := by
  have add (x y : I → ℚ) :
      eval (t.M i) (x+y) = eval (t.M i) x + eval (t.M i) y := by
    simp only [eval, Pi.add_apply, mul_add, sum_add_distrib]
  rw [propose, add, solve_eq ht.det, delta, ite_eq_right hi, add_sub_cancel]

theorem Valid.near (ht : t.Valid u B) (hB : 1 ≤ B) (i : I) :
    |t.propose u i - u i| ≤ bound I B * tol I B t.free.card := by
  rw [propose, Pi.add_apply, add_sub_cancel_left]
  refine solve_bound ht.det ht.entries hB (tol_pos I hB _) (fun j ↦ ?_) i
  by_cases hj : j ∈ t.free
  · rw [delta, ite_eq_left hj, abs_zero]
    exact (tol_pos I hB _).le
  · rw [delta, ite_eq_right hj, abs_sub_comm]
    exact ht.residual j hj

theorem Valid.extend (ht : t.Valid u B) (hB : 1 ≤ B) {r : Row I}
    (hr : ∀ j, |(r.a j : ℚ)| ≤ B)
    (pos : 0 < eval r.a (t.propose u) - r.b) (near : eval r.a u - r.b ≤ margin I B) :
    (∃ i ∈ t.free, (t.M.updateRow i r.a).det ≠ 0) ∧
      ∀ i ∈ t.free, (t.M.updateRow i r.a).det ≠ 0 → (t.put i r).Valid u B := by
  obtain ⟨sm, hn⟩ := close hB (card_le_univ t.free) hr (ht.near hB) pos near
  refine ⟨pivot ht.det ht.entries ht.agree pos sm, ?_⟩
  intro i hi hd
  have hc : t.free.card = (t.free.erase i).card + 1 := (card_erase_add_one hi).symm
  refine ⟨hd, fun j k ↦ ?_, fun j hj ↦ ?_⟩
  · change |(t.M.updateRow i r.a j k : ℚ)| ≤ B
    by_cases hji : j = i
    · subst j
      rw [updateRow_self]
      exact hr k
    · rw [updateRow_ne hji]
      exact ht.entries j k
  · change j ∉ t.free.erase i at hj
    change |eval (t.M.updateRow i r.a j) u - Function.update t.b i r.b j| ≤
      tol I B (t.free.erase i).card
    by_cases hji : j = i
    · subst j
      rw [updateRow_self, Function.update_self]
      rw [hc, tol_step I hB] at hn
      exact hn
    · rw [updateRow_ne hji, Function.update_of_ne hji]
      exact (ht.residual j (fun h ↦ hj (mem_erase.mpr ⟨hji,h⟩))).trans
        (tol_anti I hB (card_le_card (erase_subset i t.free)))

end Table
end Proofs.BeeKEM.Security.Facet
