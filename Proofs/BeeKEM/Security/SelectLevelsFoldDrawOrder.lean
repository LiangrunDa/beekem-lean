module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVoteBounded

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Sampling

variable {L w u : Nat} {B : Table m q} {I : Type}

abbrev Demand (m q : Nat) := Table m q × Table m q

def length (m q : Nat) := (q+1)*(m+1) + (q+1)*(m+1) + 1

theorem few (m q : Nat) : Fintype.card (Demand m q) < 2^length m q := by
  change Fintype.card ((Fin (m+1) → Fin (q+1) → Bool) × (Fin (m+1) → Fin (q+1) → Bool)) < _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

def order (k : Nat) (i : Slot q) (t : Transcript (User m)) : Demand m q :=
  (fun x j ↦ decide (last i t x = j.val+1),due k i t)

def good (a : Demand m q) (B : Table m q) (x : User m) :=
  (∀ j, a.1 x j = true → B x j = true) ∧ ∀ j, a.2 x j = true → B x j = false

noncomputable def errors (a : Demand m q) (B : Table m q) : Finset (User m) := by
  classical
  exact univ.filter fun x ↦ ¬ good a B x

theorem errors_eq (k : Nat) (i : Slot q) (t : Transcript (User m)) (B : Table m q) :
    errors (order k i t) B = defects B k i t := by
  classical
  ext x
  rw [← not_iff_not,sound_at]
  simp only [errors,mem_filter,mem_univ,true_and,not_not]
  simp only [order,good,decide_eq_true_eq,RightAt]

noncomputable def success [Fintype I] (T : I → Fin w → Table m q)
    (a : Demand m q) (u : Nat) : Finset I := by
  classical
  exact univ.filter fun r ↦ ∃ j, (errors a (T r j)).card ≤ u

theorem mem_success [Fintype I] {T : I → Fin w → Table m q} {r : I} {a : Demand m q} :
    r ∈ success T a u ↔ ∃ j, (errors a (T r j)).card ≤ u := by
  classical
  simp only [success,mem_filter,mem_univ,true_and]

end Sampling

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
