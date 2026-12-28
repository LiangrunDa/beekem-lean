module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleAll
public import Proofs.BeeKEM.Security.SelectLevelsPrecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

namespace Study

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (E : Study P bits m q h) (B : Rules m q) (p : PublicEvent m)

def Pass (L : Nat → Nat) (a : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → 1/2 < (E.tests hh S B p L z k).chance
    (Scheme.batch (size B L z) (width B L z) (z^a))

theorem often_iff : E.Often hh S B p L ↔ ∀ a, E.Pass hh S B p L a := Iff.rfl

theorem pass_bound {a : Nat} (yes : E.Pass hh S B p L a) :
    AccurateOn bits a (E.weight hh S (E.failure B p (E.chosen hh S B p L))) := by
  obtain ⟨l,high⟩ := yes
  refine ⟨max l (max 1 a),fun z hz k pos ↦ ?_⟩
  have low := (E.tests hh S B p L z k).pick_bound (a := a) (z := z)
    (by omega) (by omega) (high z (by omega) k pos)
  refine (mul_le_mul_right (E.compare hh S B p (E.chosen hh S B p L) z k).1 _).trans ?_
  change (z:ℝ≥0∞)^a * ENNReal.ofReal ((E.tests hh S B p L z k).risk
    ((E.tests hh S B p L z k).pick z)) ≤ 1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  exact low.le

end Study

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
