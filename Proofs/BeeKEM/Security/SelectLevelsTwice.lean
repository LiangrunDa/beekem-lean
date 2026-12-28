module

public import Proofs.BeeKEM.Security.SelectLevelsFixed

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

theorem small_of_square {v w : Nat → Nat → ℝ≥0∞} (small : UniformSmall w)
    (bound : ∀ z k, 1 ≤ k → (v z k)^2 ≤ w z k) : UniformSmall v := by
  apply UniformSmall.iff_accuracy.mpr
  intro d
  obtain ⟨l,ok⟩ := small.accuracy (d*2)
  refine ⟨l, fun z hz k hk ↦ ?_⟩
  apply le_of_not_gt
  intro gt
  have high := ENNReal.pow_lt_pow_left (by decide : 2 ≠ 0) gt
  rw [one_pow,mul_pow,← pow_mul] at high
  exact high.not_ge ((mul_le_mul_right (bound z k hk) _).trans (ok z hz k hk))

abbrev Proposals (h : Nat → Nat) (p : Grouping m q) (d : Target.Selectors m q) :=
  ∀ z, Nat → Proposal (m z) (q z) (h z) (p.size z) (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexConflict (D : Proposals h p T.d) (z k : Nat) :=
  Groups.conflictRate (p.part z k) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (D z k) (S.S z)

noncomputable def rawConflict (D : Proposals h p A.d) (z k : Nat) :=
  Groups.conflictRate (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (D z k) (S.S z)

def FlexPairs : Prop :=
  ∃ D, UniformSmall fun z k ↦ flexConflict hh S p T D z (clipped q z k)

def RawPairs : Prop :=
  ∃ D, UniformSmall fun z k ↦ rawConflict hh S p A D z (clipped q z k)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
include pm pq ph

theorem flex_pairs_iff : FlexFrequent hh S p T ↔ FlexPairs hh S p T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro freq
    let D : Proposals h p T.d := fun z k ↦
      Groups.fixed (p.part z k) (T.d z).2.2.1 (h z) (flexSurvey hh S p T z k).best
    have small := Survey.Frequent.small (width_poly p T.d pm pq ph) freq
    refine ⟨D,(small.add small).mono fun z k _ ↦ ?_⟩
    rw [← two_mul]
    exact Groups.fixed_bound _ _ _ _ _ _ _ _ _ _
  rintro ⟨D,small⟩
  rw [flex_scan_iff hh S p T pm pq ph,
    passes_iff (scan := flexScan hh S p T) (r := flexCritical hh S p T)
      (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)]
  exact small_of_square small fun z k _ ↦ Groups.critical_sq _ _ _ _ _ _ _ _ _ _

theorem raw_pairs_iff : RawFrequent hh S p A ↔ RawPairs hh S p A := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro freq
    let D : Proposals h p A.d := fun z k ↦
      Groups.fixed (p.part z k) (A.d z).2.2.1 (h z) (rawSurvey hh S p A z k).best
    have small := Survey.Frequent.small (width_poly p A.d pm pq ph) freq
    refine ⟨D,(small.add small).mono fun z k _ ↦ ?_⟩
    rw [← two_mul]
    exact Groups.fixed_bound _ _ _ _ _ _ _ _ _ _
  rintro ⟨D,small⟩
  rw [raw_scan_iff hh S p A pm pq ph,
    passes_iff (scan := rawScan hh S p A) (r := rawCritical hh S p A)
      (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)]
  exact small_of_square small fun z k _ ↦ Groups.critical_sq _ _ _ _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
