module

public import Proofs.BeeKEM.PPT.Frontier.PilotSwap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)

theorem combine_left {P : Suite} {n m q h : Nat} (x y w : Plain.Reserve P n m q h) :
    combine (combine x y) w = combine x w := rfl

open Classical in
private theorem fixed {α : Type} {n L : Nat} (pos : 0 < n) (N : Nat)
    (base : Fin n → α) (mix : α → α → α)
    (left : ∀ x y w, mix (mix x y) w = mix x w)
    (G : α → Prop) (R : α → α → Prop) (self : ∀ w, G w → R w w) (i : Fin n)
    (packed : ∀ U : Finset (Fin n), (∀ x ∈ U, G (mix (base i) (base x))) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R (mix (base i) (base x)) (mix (base i) (base y))) →
      U.card ≤ L) :
    (mean fun v : Fin (n^N) ↦ mean fun x : Fin n ↦
      let w := mix (base i) (base x)
      if G w ∧ ¬ ∃ j : Fin N, R w (mix w (base (finFunctionFinEquiv.symm v j)))
      then (1 : ℝ) else 0) ≤ (L : ℝ) / ((N : ℝ)+1) := by
  simp only [left]
  exact Training.exchange pos N (fun x ↦ G (mix (base i) (base x)))
    (fun x y ↦ R (mix (base i) (base x)) (mix (base i) (base y)))
    (fun _ ↦ self _) packed

variable {P : Nat → Suite} {bits : Nat → Nat}
    (S : Setup P bits) (m q : Nat → Nat) (z : Nat)

local notation "W" => Plain.Tapes P bits m q (Varying.height q) z
local notation "D" => Training.Draws S m q z
local notation "s" => Training.side S m q z

theorem combine_mean (f : W → ℝ) :
    (mean fun x : D ↦ f (s x)) = mean fun i : D ↦ mean fun x : D ↦ f (combine (s i) (s x)) := by
  have pos : 0 < 2 ^ Training.width S m q z := by positivity
  have law := Equiv.sum_comp (perm S m q z) (fun p ↦ f (s p.1))
  have each (i x : D) : f (s (perm S m q z (i,x)).1) = f (combine (s i) (s x)) :=
    congrArg (fun u : W × W ↦ f u.1) (perm_get S m q z i x)
  simp only [Fintype.sum_prod_type,each] at law
  calc
    _ = mean fun i : D ↦ mean fun _ : D ↦ f (s i) := by simp only [mean_const pos]
    _ = _ := by simp only [mean,← Finset.sum_div,law]

open Classical in
theorem exchange {L : Nat} (N : Nat) (G : W → Prop) (R : W → W → Prop)
    (self : ∀ w, G w → R w w)
    (packed : ∀ i : D, ∀ U : Finset D, (∀ x ∈ U, G (combine (s i) (s x))) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ R (combine (s i) (s x)) (combine (s i) (s y))) →
      U.card ≤ L) :
    (mean fun v : Fin ((2 ^ Training.width S m q z)^N) ↦ mean fun x : D ↦
      if G (s x) ∧ ¬ ∃ j : Fin N, R (s x) (combine (s x) (s (finFunctionFinEquiv.symm v j)))
      then (1 : ℝ) else 0) ≤ (L : ℝ) / ((N : ℝ)+1) := by
  let score (v : Fin ((2 ^ Training.width S m q z)^N)) (w : W) :=
    if G w ∧ ¬ ∃ j : Fin N, R w (combine w (s (finFunctionFinEquiv.symm v j)))
    then (1 : ℝ) else 0
  have pos : 0 < 2 ^ Training.width S m q z := by positivity
  refine le_of_eq_of_le (congrArg mean (funext fun v ↦ combine_mean S m q z (score v))) ?_
  rw [Phase.Learning.mean_switch]
  refine le_trans (Common.Sample.mean_le fun i ↦ ?_) (mean_const pos _).le
  exact fixed pos N s combine combine_left G R self i (packed i)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
