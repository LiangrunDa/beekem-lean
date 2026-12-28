module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckGame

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)
variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : ActiveSparse S)

open Ancestry (groups)

def FlexAncestors (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (s : Schedule q) (j : Ancestry.Tokens m q) (T : FlexCase P bits m q),
    Ancestry.FlexWitnessed hh S s j T →
      Negligible (fun z ↦ flexKI S hh T.player z (s.win z))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_ancestors_necessary (yes : Target.FlexTest hh S m q) :
    FlexAncestors hh S m q :=
  fun s _ T _ ↦ (yes T.d T.player T.fast T.before).schedule s.win s.pos

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_ancestor_cells (all : FlexAncestors hh S m q) :
    FlexCells (groups pm pq) (Ancestry.audit pm pq) hh S :=
  fun s j T only ↦ all s _ T (Ancestry.flex_witnessed pm pq s j T only)

include room sparse in
theorem flex_ancestors_late (all : FlexAncestors hh S m q) :
    FlexLate pm pq hh S := by
  intro s T only
  have bound := flex_from_cells pq (flex_ancestor_cells pm pq all) T
  have left := (Ancestry.real pm pq T.d).flex_active (hh := hh) pm pq room sparse T
  have right := (FinalTests.overdue_iff pm pq T.d).flex_active (hh := hh) pm pq room sparse T
  have low : WindowSmall q (flexEvent hh S T (FinalTests.event (overdueTest pm pq T.d))) := by
    rw [← window_iff,right.iff_small,← left.iff_small,window_iff]
    exact bound
  obtain ⟨ε,small,le⟩ := low
  refine small.mono fun z ↦ ?_
  rw [flex_fixed s hh S T only]
  exact le _ _ (s.pos z) (s.cap z)

def RawAncestors (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (s : Schedule q) (j : Ancestry.Tokens m q) (A : RawCase P bits m q),
    Ancestry.RawWitnessed hh S s j A →
      Negligible (fun z ↦ rawKI S hh A.player q z (s.win z))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_ancestors_necessary (yes : Target.RawTest hh S m q) :
    RawAncestors hh S m q :=
  fun s _ A _ ↦ (yes A.d A.player A.fast A.before).schedule s.win s.pos

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_ancestor_cells (all : RawAncestors hh S m q) :
    RawCells (groups pm pq) (Ancestry.audit pm pq) hh S :=
  fun s j A only ↦ all s _ A (Ancestry.raw_witnessed pm pq s j A only)

include room sparse in
theorem raw_ancestors_late (all : RawAncestors hh S m q) :
    RawLate pm pq hh S := by
  intro s A only
  have bound := raw_from_cells pq (raw_ancestor_cells pm pq all) A
  have left := (Ancestry.real pm pq A.d).raw_active (hh := hh) pm pq room sparse A
  have right := (FinalTests.overdue_iff pm pq A.d).raw_active (hh := hh) pm pq room sparse A
  have low : WindowSmall q (rawEvent hh S A (FinalTests.event (overdueTest pm pq A.d))) := by
    rw [← window_iff,right.iff_small,← left.iff_small,window_iff]
    exact bound
  obtain ⟨ε,small,le⟩ := low
  refine small.mono fun z ↦ ?_
  rw [raw_fixed s hh S A only]
  exact le _ _ (s.pos z) (s.cap z)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
