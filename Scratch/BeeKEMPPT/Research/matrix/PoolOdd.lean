import Scratch.BeeKEMPPT.Research.matrix.PoolResidual
import Mathlib.Algebra.Group.Units.Equiv

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Finset
open scoped BigOperators

variable {I J Ω : Type*} [DecidableEq I] [DecidableEq J]

def change (i : I) (u x : J) (π : Draw I J) : Draw I J :=
  fun j ↦ if j=i then (Equiv.swap u x).trans (π j) else π j

theorem change_twice (i : I) (u x : J) : Function.Involutive (change i u x) := by
  intro π
  funext j
  ext v
  by_cases he : j = i <;> simp [change,he]

def odd (i : I) (u x : J) (f : Draw I J → ℝ) (π : Draw I J) :=
  f π - f (change i u x π)

theorem odd_change (i : I) (u x : J) (f : Draw I J → ℝ) (π : Draw I J) :
    odd i u x f (change i u x π) = -odd i u x f π := by
  rw [odd,odd,change_twice i u x π,neg_sub]

variable [Fintype Ω] (π : Ω → Draw I J) (g : Ω → ℝ) {ε : ℝ}

def Cal (ε : ℝ) (i : I) (u x : J) (f : Draw I J → ℝ) : Prop :=
  u ≠ x → |𝔼 w, g w * odd i u x f (π w)| ≤ ε

theorem Cal.bound (he : 0 ≤ ε) {i : I} {u x : J} {f : Draw I J → ℝ}
    (h : Cal π g ε i u x f) : |𝔼 w, g w * odd i u x f (π w)| ≤ ε := by
  by_cases hu : u = x
  · subst x
    have eq (p : Draw I J) : change i u u p = p := by funext j; simp [change]
    simpa [odd,eq] using he
  · exact h hu

variable [Fintype I] [Fintype J]

private theorem compare (f : Draw I J → ℝ)
    (h : ∀ τ : Draw I J, |𝔼 w, g w * (f (π w) - f (π w * τ))| ≤ ε) :
    |𝔼 w, g w * (f (π w) - 𝔼 τ, f τ)| ≤ ε := by
  have inv (w : Ω) : (𝔼 τ, f (π w * τ)) = 𝔼 τ, f τ :=
    Fintype.expect_equiv (Equiv.mulLeft (π w)) _ f (fun _ ↦ rfl)
  have eq : (𝔼 τ, 𝔼 w, g w * (f (π w) - f (π w * τ))) =
      𝔼 w, g w * (f (π w) - 𝔼 τ, f τ) := by
    rw [expect_comm]
    simp only [← mul_expect, expect_sub_distrib, inv, Fintype.expect_const]
  rw [← eq]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun τ _ ↦ h τ)

omit [Fintype I] [Fintype J] in
def SingleCal (ε : ℝ) (a : Cell I J) : Prop :=
  ∀ x, Cal π g ε a.1 a.2.1 x (fun p ↦ B p a)

theorem single (he : 0 ≤ ε) (a : Cell I J) (hc : SingleCal π g ε a) :
    |𝔼 w, g w * S (π w) a| ≤ ε := by
  obtain ⟨i,u,v⟩ := a
  have eq (w : Ω) : S (π w) (i,u,v) = B (π w) (i,u,v) -
      𝔼 τ : Draw I J, B τ (i,u,v) := by rw [S,mean]
  simp_rw [eq]
  refine compare π g (fun p ↦ B p (i,u,v)) (fun τ ↦ ?_)
  have h := Cal.bound π g he (hc (τ i u))
  have moved (p : Draw I J) : B (change i u (τ i u) p) (i,u,v) = B (p * τ) (i,u,v) := by
    change B (change i u (τ i u) p) (i,u,v) = B p (i,τ i u,v)
    simp [B,change]
  simpa only [odd,moved] using h

def two (i : I) (u v r t : J) (p : Draw I J) := B p (i,u,v) * B p (i,r,t)

def TwoCal (ε : ℝ) (i : I) (u v r t : J) : Prop :=
  (∀ x, Cal π g ε i u x (two i u v r t)) ∧
    (∀ x y, x ≠ y → Cal π g ε i (Equiv.swap u x r) y (two i x v (Equiv.swap u x r) t))

theorem joint (he : 0 ≤ ε) (i : I) (u v r t : J) (hu : u ≠ r)
    (hc : TwoCal π g ε i u v r t) :
    |𝔼 w, g w * (two i u v r t (π w) - pair (i,u,v) (i,r,t))| ≤ 2*ε := by
  refine compare π g (two i u v r t) (fun τ ↦ ?_)
  let x := τ i u
  let y := τ i r
  let r' := Equiv.swap u x r
  have hxy : x ≠ y := (τ i).injective.ne hu
  have hxr : x ≠ r' := by
    simpa only [r',Equiv.swap_apply_left] using (Equiv.swap u x).injective.ne hu
  have first (p : Draw I J) :
      two i u v r t (change i u x p) = two i x v r' t p := by
    simp [two,change,B,r']
  have last (p : Draw I J) :
      two i x v r' t (change i r' y p) = two i u v r t (p * τ) := by
    change two i x v r' t (change i r' y p) = two i x v y t p
    simp [two,change,B,Equiv.swap_apply_of_ne_of_ne hxr hxy]
  have h1 := Cal.bound π g he (hc.1 x)
  have h2 := Cal.bound π g he (hc.2 x y hxy)
  have h := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [← expect_add_distrib,← two_mul] at h
  change |𝔼 w, (g w * odd i u x (two i u v r t) (π w) +
    g w * odd i r' y (two i x v r' t) (π w))| ≤ 2*ε at h
  simpa only [odd,first,last,← mul_add,sub_add_sub_cancel] using h

end Proofs.BeeKEM.Security.Pool
