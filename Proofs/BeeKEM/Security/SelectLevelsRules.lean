module

public import Proofs.BeeKEM.Security.SelectLevelsReleased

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

abbrev Rules (P : Nat → Suite) (m q h : Nat → Nat) :=
  ∀ z, Nat → Labels (Draw (P z) (m z) (q z) (h z)) (m z) (q z) (h z)

theorem passes_mono {a b : Nat → Nat → ℝ≥0∞ → Prop}
    (pass : Passes q a) (le : ∀ z k δ, a z k δ → b z k δ) : Passes q b := by
  intro d
  obtain ⟨l,ok⟩ := pass d
  exact ⟨l,fun z hz k pos cap ↦ le z k _ (ok z hz k pos cap)⟩

theorem passes_add {a b : Nat → Nat → ℝ≥0∞ → Prop}
    {w err : Nat → Nat → ℝ≥0∞} (exactly : ∀ z k δ, b z k δ ↔ w z k ≤ δ)
    (pass : Passes q a) (cost : ∀ z k δ, a z k δ → w z k ≤ δ + err z k)
    (small : UniformSmall fun z k ↦ err z (clipped q z k)) : Passes q b := by
  have low : UniformSmall fun z k ↦ w z (clipped q z k) - err z (clipped q z k) :=
    (passes_iff (q := q) (scan := fun z k δ ↦ w z k - err z k ≤ δ)
      (r := fun z k ↦ w z k - err z k) (fun _ _ _ ↦ Iff.rfl)).mp
      (passes_mono pass (fun z k δ yes ↦ tsub_le_iff_right.mpr (cost z k δ yes)))
  exact (passes_iff exactly).mpr ((low.add small).mono fun _ _ _ ↦ le_tsub_add)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

variable (R : Rules P m q h)

def flexRelease (z k : Nat) :=
  Groups.Released (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) (R z k)

noncomputable def flexErrors (z k : Nat) :=
  Groups.exceptionRate (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) (R z k)

def rawRelease (z k : Nat) :=
  Groups.Released (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) (R z k)

noncomputable def rawErrors (z k : Nat) :=
  Groups.exceptionRate (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) (R z k)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_released (pass : Passes q (flexRelease hh S p T R))
    (small : UniformSmall fun z k ↦ flexErrors hh S T R z (clipped q z k)) :
    Passes q (flexScan hh S p T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply passes_add (w := flexCritical hh S p T) (err := flexErrors hh S T R)
    (fun _ _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _ _) pass _ small
  intro z k δ yes
  exact Groups.critical_with_exceptions _ _ _ _ _ _ _ _ _ _ ⟨T.d z,rfl,T.before z 0⟩
    (Actor.tagged_limit (fix T.player 0) z) yes

theorem flex_all_labels
    (pass : Passes q (flexRelease hh S p T (fun _ _ ↦ Labels.all))) :
    Passes q (flexScan hh S p T) := by
  apply flex_released hh S p T _ pass
  refine ⟨_,Negligible.zero,fun _ _ _ ↦ ?_⟩
  exact (Groups.all_zero _ _ _ _ _ _ _ _).le

theorem flex_actual_iff (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    FlexFrequent hh S p T ↔ Passes q (flexRelease hh S p T (fun _ _ ↦ Labels.actual)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_scan_iff hh S p T pm pq ph]
  have eq (z k : Nat) (δ : ℝ≥0∞) : flexRelease hh S p T (fun _ _ ↦ Labels.actual) z k δ ↔
      flexScan hh S p T z k δ :=
    (Groups.actual_released_iff _ _ _ _ _ _ _ _ _ ⟨T.d z,rfl,T.before z 0⟩
      (Actor.tagged_limit (fix T.player 0) z) δ).trans (Groups.reaches_iff _ _ _ _ _ _ _ _ _ _).symm
  exact Iff.of_eq (congrArg (Passes q) (funext fun z ↦ funext fun k ↦ funext fun δ ↦
    propext (eq z k δ).symm))

theorem raw_released (pass : Passes q (rawRelease hh S p A R))
    (small : UniformSmall fun z k ↦ rawErrors hh S A R z (clipped q z k)) :
    Passes q (rawScan hh S p A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply passes_add (w := rawCritical hh S p A) (err := rawErrors hh S A R)
    (fun _ _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _ _) pass _ small
  intro z k δ yes
  exact Groups.critical_with_exceptions _ _ _ _ _ _ _ _ _ _ ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) yes

theorem raw_all_labels
    (pass : Passes q (rawRelease hh S p A (fun _ _ ↦ Labels.all))) :
    Passes q (rawScan hh S p A) := by
  apply raw_released hh S p A _ pass
  refine ⟨_,Negligible.zero,fun _ _ _ ↦ ?_⟩
  exact (Groups.all_zero _ _ _ _ _ _ _ _).le

theorem raw_actual_iff (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    RawFrequent hh S p A ↔ Passes q (rawRelease hh S p A (fun _ _ ↦ Labels.actual)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_scan_iff hh S p A pm pq ph]
  have eq (z k : Nat) (δ : ℝ≥0∞) : rawRelease hh S p A (fun _ _ ↦ Labels.actual) z k δ ↔
      rawScan hh S p A z k δ :=
    (Groups.actual_released_iff _ _ _ _ _ _ _ _ _ ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
      (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) δ).trans (Groups.reaches_iff _ _ _ _ _ _ _ _ _ _).symm
  exact Iff.of_eq (congrArg (Passes q) (funext fun z ↦ funext fun k ↦ funext fun δ ↦
    propext (eq z k δ).symm))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
