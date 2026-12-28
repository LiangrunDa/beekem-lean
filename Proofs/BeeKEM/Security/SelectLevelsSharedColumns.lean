module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSection

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration

variable {X A B I : Type} {μ : Weights X} {R S : X → X → Prop}
    {p r : X → Prop} {u δ : ℝ≥0∞}

def matchOne (f : X → A) (g : X → B) (c : A ⊕ B) (x : X) :=
  match c with
  | .inl a => f x = a
  | .inr b => g x = b

theorem columns [Nonempty B] (f : X → A) (g : X → B) (bound : Bound μ R u)
    (tiny : u < δ^2)
    (different : ∀ x, p x → ∀ y, p y → f x ≠ f y → g x ≠ g y → R x y) :
    ∃ c : A ⊕ B, μ.value (fun x ↦ p x ∧ ¬matchOne f g c x) ≤ δ + δ := by
  rcases le_or_gt (μ.value p) δ with small|big
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨.inr b,(μ.mono fun _ h ↦ h.1).trans (small.trans le_self_add)⟩
  obtain ⟨x,hx,close⟩ := bound.anchor tiny big
  let left (y : X) := p y ∧ f y = f x ∧ g y ≠ g x
  let right (y : X) := p y ∧ f y ≠ f x ∧ g y = g x
  have cross : ∀ y, left y → ∀ z, right z → R y z := by
    intro y hy z hz
    exact different y hy.1 z hz.1 (fun eq ↦ hz.2.1 (eq.symm.trans hy.2.1))
      (fun eq ↦ hy.2.2 (eq.trans hz.2.2))
  rcases bound.side tiny cross with one|two
  · refine ⟨.inr (g x),(μ.mono ?_).trans ((μ.union_le left (R x)).trans (add_le_add one close))⟩
    rintro y ⟨hy,ne⟩
    change g y ≠ g x at ne
    by_cases eq : f y = f x
    · exact .inl ⟨hy,eq,ne⟩
    exact .inr (different x hx y hy (Ne.symm eq) (Ne.symm ne))
  refine ⟨.inl (f x),(μ.mono ?_).trans ((μ.union_le right (R x)).trans (add_le_add two close))⟩
  rintro y ⟨hy,ne⟩
  change f y ≠ f x at ne
  by_cases eq : g y = g x
  · exact .inl ⟨hy,ne,eq⟩
  exact .inr (different x hx y hy (Ne.symm ne) (Ne.symm eq))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Couple
