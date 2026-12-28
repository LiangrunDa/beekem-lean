module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Panels

open Attention (Law mass noEdit)

abbrev Rates := Nat → Nat → Nat → Nat → ℝ

def Legal (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ z k, Empirical.Legal (Varying.positive q z) k (d z).2.2.1 (p z k)

def Calibrated (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (R : Rates) :=
  ∀ z k, Empirical.Calibrated (W z k) k (height q z) (d z).2.2.1 (p z k) (R z k)

def Pass (q : Nat → Nat) (R : Rates) (a : Nat) (L : Nat → Nat) :=
  ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → 1/2 < R z (clipped q z k) (z^a) (L z)

def Flexible (q : Nat → Nat) (R : Rates) :=
  ∀ a : Nat, ∃ L : Nat → Nat, PolyBound L ∧ Pass q R a L

def Fixed (q : Nat → Nat) (R : Rates) :=
  ∃ L : Nat → Nat, PolyBound L ∧ ∀ a, Pass q R a L

def lost (d : Target.Selectors m q) (p : PublicEvent m) (C : References m q) : PublicEvent m :=
  fun z k ↦ Empirical.missed k (d z).2.2.1 (p z k) (C.table z k)

noncomputable def optimum (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (pl : PolyBound L) : References m q :=
  ⟨L,pl,fun z k ↦ Empirical.best (W z k) k (height q z) (d z).2.2.1 (p z k) (L z)⟩

variable {d : Target.Selectors m q} {W : Law m} {p : PublicEvent m}
    {C : References m q} {R : Rates} {a : Nat}

theorem Calibrated.accurate (cmp : Calibrated W d p R) (pl : PolyBound L)
    (test : Pass q R a L) : Accuracy a (mass q W (lost d p (optimum W d p pl))) := by
  obtain ⟨l,ok⟩ := test
  refine ⟨l,fun z hz k pos ↦ ?_⟩
  have small := (cmp z (clipped q z k)).sound (ok z hz k pos)
  rw [Nat.cast_pow] at small
  exact small

theorem Calibrated.test (cmp : Calibrated W d p R)
    (small : Accuracy (a+1) (mass q W (lost d p C))) : Pass q R a C.width := by
  obtain ⟨l,ok⟩ := small
  refine ⟨max l 32,fun z hz k pos ↦ ?_⟩
  obtain ⟨ge,cap⟩ := max_le_iff.mp hz
  have plenty : (32:ℝ≥0∞) ≤ z := by exact_mod_cast cap
  apply lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 3/4)
  apply (cmp z (clipped q z k) (z^a) (C.width z)).2 (C.table z (clipped q z k))
  have bound := ok z ge k pos
  rw [pow_succ'] at bound
  rw [Nat.cast_pow]
  exact (mul_le_mul' (mul_le_mul' plenty le_rfl) le_rfl).trans bound

end Panels

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
