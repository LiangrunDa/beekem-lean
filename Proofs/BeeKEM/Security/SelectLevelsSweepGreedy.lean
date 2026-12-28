module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

namespace Weights

variable [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop) (p : X → Prop)

noncomputable def rest : Nat → X → Prop
  | 0 => p
  | n+1 =>
    let r := rest n
    fun x ↦ r x ∧ ¬hit (Classical.choose (μ.best r hit)) x

noncomputable def pick (n : Nat) :=
  Classical.choose (μ.best (μ.rest hit p n) hit)

theorem rest_succ (n : Nat) :
    μ.rest hit p (n+1) = fun x ↦ μ.rest hit p n x ∧ ¬ hit (μ.pick hit p n) x := by
  rw [rest]
  rfl

theorem pick_best (n : Nat) (i : I) :
    μ.value (fun x ↦ μ.rest hit p n x ∧ hit i x) ≤
      μ.value (fun x ↦ μ.rest hit p n x ∧ hit (μ.pick hit p n) x) :=
  Classical.choose_spec (μ.best (μ.rest hit p n) hit) i

theorem rest_le {s n : Nat} (le : s ≤ n) (x : X) :
    μ.rest hit p n x → μ.rest hit p s x := by
  induction le with
  | refl => exact id
  | step _ ih =>
    rw [rest_succ]
    exact fun yes ↦ ih yes.1

theorem rest_iff (n : Nat) (x : X) :
    μ.rest hit p n x ↔ p x ∧ ∀ j < n, ¬ hit (μ.pick hit p j) x := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [rest_succ]
    simp only [ih,Nat.forall_lt_succ_right]
    tauto

theorem rest_eq_miss (n : Nat) :
    μ.rest hit p n = miss p hit (fun j : Fin n ↦ μ.pick hit p j.val) := by
  funext x
  rw [rest_iff,miss]
  exact propext (and_congr_right fun _ ↦
    ⟨fun all j ↦ all _ j.isLt,fun all j hj ↦ all ⟨j,hj⟩⟩)

end Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
