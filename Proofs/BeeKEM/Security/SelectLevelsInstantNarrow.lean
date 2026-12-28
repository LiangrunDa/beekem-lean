module

public import Proofs.BeeKEM.Security.SelectLevelsInstantEntries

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

namespace Immediate

open Forecast (expanded longer)

open Forecast (Menus Short)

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
variable (one : FlexCheck S m (expanded m q))
include one

theorem flex_menu (T : FlexCase P bits m q) {E : Menus m q} (few : Short E) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (Forecast.flexRest hh S T.d T.player E) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact (flex_plans pm pq room one T).iff few (Disclosure.flex_capped hh S T.player)
    (Forecast.flex_decompose hh S T.d E T.before)

theorem flex_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : Target.FlexTest hh S m q := by
  intro a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  have short : Short (m := m) (q := q) (fun _ ↦ Finset.univ) := by
    simpa only [Short,Finset.card_univ,Reserve.plans] using few
  exact (flex_menu pm pq room one c short).mpr
    ⟨_,Negligible.zero,fun z k _ _ ↦ by simp [Forecast.flex_empty]⟩

variable (T : FlexCase P bits m q)
include pL pos

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq,← Separation.flex_rest]
  exact Separation.Entries.iff pq pL pos (flex_slots pm pq room pL one T)
    (Disclosure.flex_capped hh S T.player) (Separation.flex_decompose hh S T.d L T.before)

theorem flex_support (few : flexSupports hh S T (fun z k t ↦
      Screen.Accept k (T.d z).2.2.1.val t → FilterBook.price k (T.d z).2.2.1 t ≤ L z)) :
    UniformSmall (flexKI S hh T.player) := by
  apply (flex_iff pm pq room pL pos one T).mpr
  apply flex_small_of_mass hh S T
  have eq : Separation.excess T.d L = exceptFor (exceptFor (Separation.excess T.d L)) := by
    funext z k t
    exact propext not_not.symm
  rw [eq]
  apply flex_mass_zero hh S T
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

end

section
variable (one : RawCheck S m (expanded m q))
include one

theorem raw_menu (A : RawCase P bits m q) {E : Menus m q} (few : Short E) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (Forecast.rawRest hh S A.d A.player E) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact (raw_plans pm pq room one A).iff few (Disclosure.raw_capped hh S A.player)
    (Forecast.raw_decompose hh S A.d E A.before)

theorem raw_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : Target.RawTest hh S m q := by
  intro a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  have short : Short (m := m) (q := q) (fun _ ↦ Finset.univ) := by
    simpa only [Short,Finset.card_univ,Reserve.plans] using few
  exact (raw_menu pm pq room one c short).mpr
    ⟨_,Negligible.zero,fun z k _ _ ↦ by simp [Forecast.raw_empty]⟩

variable (A : RawCase P bits m q)
include pL pos

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq,← Separation.raw_rest]
  exact Separation.Entries.iff pq pL pos (raw_slots pm pq room pL one A)
    (Disclosure.raw_capped hh S A.player) (Separation.raw_decompose hh S A.d L A.before)

theorem raw_support (few : rawSupports hh S A (fun z k t ↦
      Screen.Accept k (A.d z).2.2.1.val t → FilterBook.price k (A.d z).2.2.1 t ≤ L z)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply (raw_iff pm pq room pL pos one A).mpr
  apply raw_small_of_mass hh S A
  have eq : Separation.excess A.d L = exceptFor (exceptFor (Separation.excess A.d L)) := by
    funext z k t
    exact propext not_not.symm
  rw [eq]
  apply raw_mass_zero hh S A
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

end

end Immediate

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
