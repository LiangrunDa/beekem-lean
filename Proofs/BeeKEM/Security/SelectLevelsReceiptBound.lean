module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptSheets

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Automatic

open Forecast (expanded longer upper)
open Cost (Tick)

def ceiling (m q : Nat → Nat) := fun z ↦ min ((q z+2)^(m z+1)) (2^(q z+1))

theorem ceiling_pos (m q : Nat → Nat) (z : Nat) : 0 < ceiling m q z :=
  lt_min (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)

theorem ceiling_limit {z k : Nat} {i : Slot (q z)} {t : Transcript (User (m z))}
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    FilterBook.price k i t ≤ ceiling m q z := by
  have endAt : i.val+1 ≤ q z+1 := i.isLt
  refine le_min ?_ ((FilterBook.by_slot log hit).trans (Nat.pow_le_pow_right (by decide) endAt))
  have len := (FilterBook.length_le log hit).trans (endAt.trans (Nat.le_succ _))
  have size : (FilterBook.bar i t).card ≤ m z+1 := by
    rw [FilterBook.bar_card log hit.2.2]
    simpa only [User,Fintype.card_fin] using Finset.card_le_univ (Participation.authors i t)
  exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left len _).trans
    (Nat.pow_le_pow_right (by omega) size))

theorem ceiling_poly (size : PolyBound (fun z ↦ (q z+2)^(m z+1))) : PolyBound (ceiling m q) := by
  obtain ⟨a,b,ok⟩ := size
  exact ⟨a,b,fun z h ↦ (min_le_left _ _).trans (ok z h)⟩

theorem ceiling_short (m : Nat → Nat) (size : PolyBound (fun z ↦ 2^(q z+1))) :
    PolyBound (ceiling m q) := by
  obtain ⟨a,b,ok⟩ := size
  exact ⟨a,b,fun z h ↦ (min_le_right _ _).trans (ok z h)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

    (pL : PolyBound L) (pos : ∀ z, 0 < L z)

include pm pq room

section
variable (one : FlexTables S m q L) (T : FlexCase P bits m q)
include pL pos one

theorem flex_tail :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq,← Separation.flex_rest]
  exact Separation.Entries.iff pq pL pos (flex_slots pm pq room pL one T)
    (Disclosure.flex_capped hh S T.player) (Separation.flex_decompose hh S T.d L T.before)

theorem flex_support (few : flexSupports hh S T (fun z k t ↦
      Screen.Accept k (T.d z).2.2.1.val t → FilterBook.price k (T.d z).2.2.1 t ≤ L z)) :
    UniformSmall (flexKI S hh T.player) := by
  apply (flex_tail pm pq room pL pos one T).mpr
  apply flex_small_of_mass hh S T
  have eq : Separation.excess T.d L = exceptFor (exceptFor (Separation.excess T.d L)) := by
    funext z k t
    exact propext not_not.symm
  rw [eq]
  apply flex_mass_zero hh S T
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

theorem flex_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  constructor
  · intro all T
    exact (flex_tail pm pq room pL pos one T).mp (all _ _ T.fast T.before)
  intro tiny a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (flex_tail pm pq room pL pos one c).mpr (tiny c)

end

theorem flex_full (size : PolyBound (ceiling m q)) (one : FlexTables S m q (ceiling m q)) :
    Target.FlexTest hh S m q := by
  intro a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  apply flex_support pm pq room size (ceiling_pos m q) one c
  intro z k _ _ bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (flexPlayer c.player 0 z (Derived.tags ω.1))
    (Derived.transform (S.enc z) (S.decode z))
  exact ceiling_limit (m := m) (q := q) (z := z) log hit

section
variable (one : RawTables S m q L) (A : RawCase P bits m q)
include pL pos one

theorem raw_tail :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq,← Separation.raw_rest]
  exact Separation.Entries.iff pq pL pos (raw_slots pm pq room pL one A)
    (Disclosure.raw_capped hh S A.player) (Separation.raw_decompose hh S A.d L A.before)

theorem raw_support (few : rawSupports hh S A (fun z k t ↦
      Screen.Accept k (A.d z).2.2.1.val t → FilterBook.price k (A.d z).2.2.1 t ≤ L z)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply (raw_tail pm pq room pL pos one A).mpr
  apply raw_small_of_mass hh S A
  have eq : Separation.excess A.d L = exceptFor (exceptFor (Separation.excess A.d L)) := by
    funext z k t
    exact propext not_not.symm
  rw [eq]
  apply raw_mass_zero hh S A
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

theorem raw_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  constructor
  · intro all A
    exact (raw_tail pm pq room pL pos one A).mp (all _ _ A.fast A.before)
  intro tiny a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (raw_tail pm pq room pL pos one c).mpr (tiny c)

end

theorem raw_full (size : PolyBound (ceiling m q)) (one : RawTables S m q (ceiling m q)) :
    Target.RawTest hh S m q := by
  intro a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  apply raw_support pm pq room size (ceiling_pos m q) one c
  intro z k _ _ bit ω hit
  have log := Timing.actual_derived (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    k ω (fun _ ↦ bit) (rawPlayer q c.player 0 z) Data.unchanged
  exact ceiling_limit (m := m) (q := q) (z := z) log hit

end Automatic

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
