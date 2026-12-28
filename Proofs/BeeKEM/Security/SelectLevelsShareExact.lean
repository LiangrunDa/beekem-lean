module

public import Proofs.BeeKEM.Security.SelectLevelsShareCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop)
    (p : X → Prop) (fallback : X → I)

variable (valid : ∀ x, p x → hit (fallback x) x) {B n : Nat} {i : I} {x : X}
include valid

theorem popular_iff : μ.Popular hit p fallback B i ↔
    ∃ j < μ.cutoff hit p B, μ.pick hit p j = i := by
  constructor
  · intro yes
    by_contra! no
    exact yes.not_ge ((mul_le_mul_right (μ.mono (μ.block_sub hit p fallback valid no)) _).trans
      (μ.quiet hit p B i))
  rintro ⟨j,lt,rfl⟩
  exact μ.popular_before hit p fallback lt

theorem popular_hit (yes : p x) (works : hit i x) (big : μ.Popular hit p fallback B i) :
    μ.Popular hit p fallback B (μ.assign hit p fallback x) := by
  obtain ⟨j,lt,rfl⟩ := (μ.popular_iff hit p fallback valid).mp big
  have gone : ¬ μ.rest hit p (μ.cutoff hit p B) x :=
    fun rem ↦ ((μ.rest_iff hit p _ _).mp rem).2 _ lt works
  obtain ⟨a,ha,eq⟩ := μ.assign_earlier hit p fallback yes gone
  rw [eq]
  exact μ.popular_before hit p fallback ha

theorem hot_iff (yes : p x) : μ.Popular hit p fallback B (μ.assign hit p fallback x) ↔
    ∃ i, μ.Popular hit p fallback B i ∧ hit i x :=
  ⟨fun big ↦ ⟨_,big,μ.assigned hit p fallback (valid x yes)⟩,
    fun ⟨_,big,ok⟩ ↦ μ.popular_hit hit p fallback valid yes ok big⟩

theorem quiet_iff (B : Nat) (x : X) :
    μ.rest hit p (μ.cutoff hit p B) x ↔
      p x ∧ ¬ μ.Popular hit p fallback B (μ.assign hit p fallback x) := by
  rw [rest_iff]
  apply and_congr_right
  intro yes
  rw [μ.hot_iff hit p fallback valid yes]
  constructor
  · rintro no ⟨i,pop,ok⟩
    obtain ⟨j,lt,rfl⟩ := (μ.popular_iff hit p fallback valid).mp pop
    exact no j lt ok
  intro no j lt ok
  exact no ⟨_,μ.popular_before hit p fallback lt,ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights
