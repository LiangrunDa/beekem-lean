module

public import Proofs.BeeKEM.Security.SelectLevelsConeAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop)
    (p : X → Prop) (fallback : X → I)

noncomputable def assign (x : X) : I := by
  classical
  exact if h : ∃ j, hit (μ.pick hit p j) x then μ.pick hit p (Nat.find h) else fallback x

theorem assigned {x : X} (valid : hit (fallback x) x) : hit (μ.assign hit p fallback x) x := by
  classical
  unfold assign
  split
  · rename_i h
    exact Nat.find_spec h
  exact valid

theorem assign_earlier {x : X} {n : Nat} (yes : p x) (no : ¬ μ.rest hit p n x) :
    ∃ j < n, μ.assign hit p fallback x = μ.pick hit p j := by
  classical
  rw [rest_iff] at no
  have miss := (not_and.mp no) yes
  push Not at miss
  obtain ⟨j,lt,ok⟩ := miss
  have ex : ∃ j, hit (μ.pick hit p j) x := ⟨j,ok⟩
  exact ⟨Nat.find ex,lt_of_le_of_lt (Nat.find_min' ex ok) lt,by simp [assign,ex]⟩

theorem assign_now {x : X} {n : Nat} (rem : μ.rest hit p n x)
    (yes : hit (μ.pick hit p n) x) :
    μ.assign hit p fallback x = μ.pick hit p n := by
  classical
  have ex : ∃ j, hit (μ.pick hit p j) x := ⟨n,yes⟩
  have eq : Nat.find ex = n := le_antisymm (Nat.find_min' ex yes)
    (le_of_not_gt fun small ↦ ((μ.rest_iff hit p n x).mp rem).2 _ small (Nat.find_spec ex))
  simp [assign,ex,eq]

def block (i : I) (x : X) : Prop := p x ∧ μ.assign hit p fallback x = i

theorem block_now (n : Nat) :
    μ.value (fun x ↦ μ.rest hit p n x ∧ hit (μ.pick hit p n) x) ≤
      μ.value (μ.block hit p fallback (μ.pick hit p n)) :=
  μ.mono fun x h ↦ ⟨((μ.rest_iff hit p n x).mp h.1).1,μ.assign_now hit p fallback h.1 h.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights
