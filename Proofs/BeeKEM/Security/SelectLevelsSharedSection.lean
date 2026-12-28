module

public import Proofs.BeeKEM.Security.SelectLevelsSharedPairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration

variable {X A B I : Type} {μ : Weights X} {R S : X → X → Prop}
    {p r : X → Prop} {u δ : ℝ≥0∞}

def Bound (μ : Weights X) (R : X → X → Prop) (u : ℝ≥0∞) :=
  ∀ (s : X → Prop) (a : ℝ≥0∞), (∀ x, s x → a ≤ μ.value (R x)) → μ.value s * a ≤ u

noncomputable def pressure (μ : Weights X) (R : X → X → Prop) : ℝ≥0∞ :=
  ⨆ (s : X → Prop) (a : ℝ≥0∞) (_ : ∀ x, s x → a ≤ μ.value (R x)), μ.value s * a

theorem pressure_le : pressure μ R ≤ u ↔ Bound μ R u := by
  simp only [pressure,iSup_le_iff,Bound]

theorem intrinsic (μ : Weights X) (R : X → X → Prop) : Bound μ R (pressure μ R) :=
  pressure_le.mp le_rfl

theorem Bound.mono (bound : Bound μ R u) (sub : ∀ x y, S x y → R x y) : Bound μ S u :=
  fun s a h ↦ bound s a fun x hx ↦ (h x hx).trans (μ.mono (sub x))

theorem Bound.rect (bound : Bound μ R u) (all : ∀ x, p x → ∀ y, r y → R x y) :
    μ.value p * μ.value r ≤ u :=
  bound p _ fun x hx ↦ μ.mono (all x hx)

theorem Bound.side (bound : Bound μ R u) (tiny : u < δ^2)
    (all : ∀ x, p x → ∀ y, r y → R x y) : μ.value p ≤ δ ∨ μ.value r ≤ δ := by
  by_contra! big
  rw [sq] at tiny
  exact tiny.not_ge ((mul_le_mul' big.1.le big.2.le).trans (bound.rect all))

theorem Bound.anchor (bound : Bound μ R u) (tiny : u < δ^2) (big : δ < μ.value p) :
    ∃ x, p x ∧ μ.value (R x) ≤ δ := by
  by_contra! large
  rw [sq] at tiny
  exact tiny.not_ge ((mul_le_mul' big.le le_rfl).trans (bound p δ fun x hx ↦ (large x hx).le))

theorem Bound.failure (μ : Weights X) (sub : ∀ x y, R x y → p x ∨ p y) :
    Bound μ R (2 * μ.value p) := by
  intro s a h
  by_cases le : a ≤ μ.value p
  · exact mul_le_mul' (μ.bound _) le
  have all : ∀ x, s x → p x := by
    intro x hx
    by_contra no
    exact le ((h x hx).trans (μ.mono fun y hy ↦ (sub x y hy).resolve_left no))
  by_cases any : ∃ x, s x
  · obtain ⟨x,hx⟩ := any
    rw [mul_comm]
    exact mul_le_mul' ((h x hx).trans (μ.bound _)) (μ.mono all)
  have zero := (μ.mono (r := fun _ ↦ False) fun x hx ↦ any ⟨x,hx⟩).trans_eq μ.empty
  rw [nonpos_iff_eq_zero.mp zero,zero_mul]
  exact zero_le

theorem pressure_cap (μ : Weights X) (R : X → X → Prop) : pressure μ R ≤ 4 := by
  apply le_trans (pressure_le.mpr (Bound.failure μ (p := fun _ ↦ True) fun _ _ _ ↦ .inl trivial))
  exact (mul_le_mul' le_rfl (μ.bound _)).trans_eq (by norm_num)

theorem many [Fintype I] (μ : Weights X) (f : I → X → Prop)
    (few : ∀ i, μ.value (f i) ≤ δ) : μ.value (fun x ↦ ∃ i, f i x) ≤ Fintype.card I * δ := by
  have sum := (μ.exists_le f univ).trans (sum_le_sum fun i _ ↦ few i)
  simpa only [mem_univ,true_and,sum_const,card_univ,nsmul_eq_mul] using sum

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple
