module

public import Proofs.BeeKEM.Security.SelectLevelsOneCell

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

variable {G : Grouping m q} {D : Target.Selectors m q → Spot.Test m q}

def FlexCells (G : Grouping m q) (D : Target.Selectors m q → Spot.Test m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (j : Choice G) (T : FlexCase P bits m q),
    FlexOnly s (cell T.d G (D T.d) j) T →
      Negligible (fun z ↦ flexKI S hh T.player z (s.win z))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_cells_necessary (yes : Target.FlexTest hh S m q) :
    FlexCells G D hh S :=
  fun s _ T _ ↦ (yes T.d T.player T.fast T.before).schedule s.win s.pos

include pq in
theorem flex_each (ok : FlexCells G D hh S) (T : FlexCase P bits m q) :
    Each T.d G (FinalTests.event (D T.d)) (flexScore hh S T) := by
  intro s j
  let u := cell T.d G (D T.d) j
  have good := ok s j (selectFlex pq s u T) (flex_same pq s u T)
  have eq (z : Nat) : flexKI S hh (selectFlex pq s u T).player z (s.win z) =
      ENNReal.ofReal |Spot.component T.d (FinalTests.event (D T.d)) G
        (flexScore hh S T) z (s.win z) (j z)| := by
    rw [flex_rate,show u = cell T.d G (D T.d) j from rfl,magnitude,flexEvent,event_cell]
    rfl
  simp only [eq] at good
  exact good

include pq in
theorem flex_from_cells (ok : FlexCells G D hh S) (T : FlexCase P bits m q) :
    WindowSmall q (flexEvent hh S T (FinalTests.event (D T.d))) :=
  from_each _ _ _ _ (flex_additive hh S T) (flex_each pq ok T)

def RawCells (G : Grouping m q) (D : Target.Selectors m q → Spot.Test m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (j : Choice G) (A : RawCase P bits m q),
    RawOnly s (cell A.d G (D A.d) j) A →
      Negligible (fun z ↦ rawKI S hh A.player q z (s.win z))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_cells_necessary (yes : Target.RawTest hh S m q) :
    RawCells G D hh S :=
  fun s _ A _ ↦ (yes A.d A.player A.fast A.before).schedule s.win s.pos

include pq in
theorem raw_each (ok : RawCells G D hh S) (A : RawCase P bits m q) :
    Each A.d G (FinalTests.event (D A.d)) (rawScore hh S A) := by
  intro s j
  let u := cell A.d G (D A.d) j
  have good := ok s j (selectRaw pq s u A) (raw_same pq s u A)
  have eq (z : Nat) : rawKI S hh (selectRaw pq s u A).player q z (s.win z) =
      ENNReal.ofReal |Spot.component A.d (FinalTests.event (D A.d)) G
        (rawScore hh S A) z (s.win z) (j z)| := by
    rw [raw_rate,show u = cell A.d G (D A.d) j from rfl,magnitude,rawEvent,event_cell]
    rfl
  simp only [eq] at good
  exact good

include pq in
theorem raw_from_cells (ok : RawCells G D hh S) (A : RawCase P bits m q) :
    WindowSmall q (rawEvent hh S A (FinalTests.event (D A.d))) :=
  from_each _ _ _ _ (raw_additive hh S A) (raw_each pq ok A)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
