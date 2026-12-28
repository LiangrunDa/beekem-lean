module

public import Proofs.BeeKEM.Security.SelectLevelsReduction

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

structure Grouping (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  part : ∀ z, Nat → Partition (m z) (q z) (size z)
  code : ∀ z k, Classifier (part z k)
  time : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (code z k).Within (p z)

def Grouping.one (m q : Nat → Nat) : Grouping m q where
  size _ := 1
  poly := PolyBound.const 1
  part _ _ _ _ := 0
  code _ _ := ⟨fun _ _ ↦ ⟨0,1⟩,fun _ _ ↦ rfl⟩
  time := ⟨_,PolyBound.const 1,fun _ _ _ _ _ _ _ ↦ le_rfl⟩

structure FlexCase (P : Nat → Suite) (bits m q : Nat → Nat) where
  σ : Nat → Type
  d : Target.Selectors m q
  player : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0)
  fast : FlexFast player
  before : Target.FlexBefore d player

structure RawCase (P : Nat → Suite) (bits m q : Nat → Nat) where
  σ : Nat → Type
  d : Target.Selectors m q
  player : Phase.Private.Original P bits m σ (fun _ ↦ 0)
  fast : RawFast q player
  before : Target.RawBefore d player

def CompatibleSets {m q h : Nat} (C : Set (Evidence m q h)) (i : Slot q) : Prop :=
  ∀ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C →
    W.card ≤ (m+1)+(i.val+1) → Evidence.Joint (↑W : Set (Evidence m q h)) i

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def FlexJoint : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ r, CompatibleSets
    (Groups.reached (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
      k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) r) (T.d z).2.2.1

def RawJoint : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ r, CompatibleSets
    (Groups.reached (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
      k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) r) (A.d z).2.2.1

noncomputable def flexTable : Plans m q p.size := fun z k ↦
  Groups.canonical (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)

noncomputable def rawTable : Plans m q p.size := fun z k ↦
  Groups.canonical (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

noncomputable def flexItem : Paper.Menu P :=
  flexMenu (packed (flexTable hh S p T) T.d h) p.code hh S T.d T.player

noncomputable def rawItem : Paper.Menu P :=
  rawMenu (packed (rawTable hh S p A) A.d h) p.code hh S A.d A.player

noncomputable def rawExtra : RandomBits.OutputClass P bits :=
  rawRoot (packed (rawTable hh S p A) A.d h) p.code hh S A.d A.player

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
theorem flex_joint_iff :
    FlexJoint hh S p T ↔ FlexRange (flexTable hh S p T) hh S T.d T.player := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro good z k pos le
    apply Groups.canonical_covers
    exact (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mpr (good z k pos le)
  intro good z k pos le
  apply (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mp
  exact (Groups.compatible_iff _ _ _ _ _ _ _ _ _).mpr ⟨_,good z k pos le⟩

theorem raw_joint_iff :
    RawJoint hh S p A ↔ RawRange (rawTable hh S p A) hh S A.d A.player := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  constructor
  · intro good z k pos le
    apply Groups.canonical_covers
    exact (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mpr (good z k pos le)
  intro good z k pos le
  apply (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mp
  exact (Groups.compatible_iff _ _ _ _ _ _ _ _ _).mpr ⟨_,good z k pos le⟩

variable {hh S p T A}

theorem FlexJoint.of_range (G : Plans m q p.size) (same : ∀ z k, (G z k).part = p.part z k)
    (covers : FlexRange G hh S T.d T.player) : FlexJoint hh S p T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro z k pos le
  rw [← same]
  apply (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mp
  exact (Groups.compatible_iff _ _ _ _ _ _ _ _ _).mpr ⟨(G z k).profile,covers z k pos le⟩

theorem RawJoint.of_range (G : Plans m q p.size) (same : ∀ z k, (G z k).part = p.part z k)
    (covers : RawRange G hh S A.d A.player) : RawJoint hh S p A := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro z k pos le
  rw [← same]
  apply (Groups.compatible_finite _ _ _ _ _ _ _ _ _).mp
  exact (Groups.compatible_iff _ _ _ _ _ _ _ _ _).mpr ⟨(G z k).profile,covers z k pos le⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
