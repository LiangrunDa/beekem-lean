module

public import Proofs.BeeKEM.Security.SelectLevelsCritical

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

def Passes (q : Nat → Nat) (scan : Nat → Nat → ℝ≥0∞ → Prop) : Prop :=
  ∀ d : Nat, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → scan z k (1 / (↑(z^d) : ℝ≥0∞))

theorem passes_iff {scan : Nat → Nat → ℝ≥0∞ → Prop} {r : Nat → Nat → ℝ≥0∞}
    (exactly : ∀ z k δ, scan z k δ ↔ r z k ≤ δ) :
    Passes q scan ↔ UniformSmall (fun z k ↦ r z (clipped q z k)) := by
  rw [UniformSmall.iff_accuracy]
  unfold Passes Accuracy
  simp only [exactly, ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top),
    Nat.cast_pow]
  constructor
  · intro pass d
    obtain ⟨l,high⟩ := pass d
    refine ⟨l,fun z hz k hk ↦ ?_⟩
    rw [mul_comm]
    exact high z hz _ (clipped_pos q z hk) (clipped_le q z k)
  intro small d
  obtain ⟨l,bound⟩ := small d
  refine ⟨l,fun z hz k hk le ↦ ?_⟩
  have eq : clipped q z k = k := min_eq_left le
  rw [mul_comm, ← eq]
  exact bound z hz k hk

theorem frequent_iff_passes {w n : Nat → Nat}
    (pw : PolyBound w) (pn : PolyBound n) (E : ∀ z, Nat → Survey (w z))
    (scan : Nat → Nat → ℝ≥0∞ → Prop) (r : Nat → Nat → ℝ≥0∞)
    (exactly : ∀ z k δ, scan z k δ ↔ r z k ≤ δ)
    (lo : ∀ z k, r z k ≤ Survey.least E z k)
    (hi : ∀ z k, Survey.least E z k ≤ n z * r z k) :
    Survey.Frequent (fun z k ↦ E z (clipped q z k)) ↔ Passes q scan := by
  rw [passes_iff exactly]
  constructor
  · intro freq
    exact (freq.small pw).mono fun z k _ ↦ lo z (clipped q z k)
  intro small
  apply Survey.RareConflict.frequent
  apply Survey.Possible.rare
  apply Survey.small_iff_possible.mp
  exact (small.mul_poly pn).mono fun z k _ ↦ hi z (clipped q z k)

def items (p : Grouping m q) (d : Target.Selectors m q) (z : Nat) :=
  p.size z * ((m z+1) + ((d z).2.2.1.val+1))

theorem items_poly (p : Grouping m q) (d : Target.Selectors m q)
    (pm : PolyBound m) (pq : PolyBound q) : PolyBound (items p d) := by
  obtain ⟨a,b,ok⟩ := p.poly.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))
  exact ⟨a,b,fun z hz ↦ (Nat.mul_le_mul_left (p.size z)
    (Nat.add_le_add_left (d z).2.2.1.isLt (m z+1))).trans (ok z hz)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def flexScan (z k : Nat) :=
  Groups.Reaches (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)

def rawScan (z k : Nat) :=
  Groups.Reaches (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

noncomputable def flexCritical (z k : Nat) :=
  Groups.critical (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)

noncomputable def rawCritical (z k : Nat) :=
  Groups.critical (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
include pm pq ph

theorem flex_scan_iff : FlexFrequent hh S p T ↔ Passes q (flexScan hh S p T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact frequent_iff_passes (width_poly p T.d pm pq ph) (items_poly p T.d pm pq)
    (flexSurvey hh S p T) _ (flexCritical hh S p T)
    (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)
    (fun _ _ ↦ Groups.critical_le _ _ _ _ _ _ _ _ _)
    (fun _ _ ↦ Groups.best_le_critical _ _ _ _ _ _ _ _ _)

theorem raw_scan_iff : RawFrequent hh S p A ↔ Passes q (rawScan hh S p A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact frequent_iff_passes (width_poly p A.d pm pq ph) (items_poly p A.d pm pq)
    (rawSurvey hh S p A) _ (rawCritical hh S p A)
    (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)
    (fun _ _ ↦ Groups.critical_le _ _ _ _ _ _ _ _ _)
    (fun _ _ ↦ Groups.best_le_critical _ _ _ _ _ _ _ _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
