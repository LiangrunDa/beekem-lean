module

public import Proofs.BeeKEM.Security.SelectLevelsFilterShort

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

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

def excess (a : Target.Selectors m q) (L : Nat → Nat) : PublicEvent m :=
  fun z k ↦ FilterBook.Heavy (L z) k (a z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_rest (T : FlexCase P bits m q) (L : Nat → Nat) :
    flexRest hh S T.d T.player L = flexEvent hh S T (excess T.d L) := by
  funext z k
  rw [flexRest,Forecast.fixed_mean]
  rfl

theorem raw_rest (A : RawCase P bits m q) (L : Nat → Nat) :
    rawRest hh S A.d A.player L = rawEvent hh S A (excess A.d L) := by
  funext z k
  rw [rawRest,Forecast.fixed_mean]
  rfl

variable {hh S}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z)
include pm pq room pL

section
variable (one : FlexOne S m (expanded m q)) (T : FlexCase P bits m q)
include one

theorem flex_entries : Entries (flexRows (L := L) hh S T.d T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro w d
  have tiny := one _ (flex_fast S.fill w T.d d pm pq pL T.fast)
  simpa only [Phase.Private.flex_eq,magnitude,flex_total hh S room w T.d d T.before] using tiny

include pos

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (excess T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq,← flex_rest]
  exact Entries.iff pq pL pos (flex_entries pm pq room pL one T)
    (Disclosure.flex_capped hh S T.player) (flex_decompose hh S T.d L T.before)

theorem flex_rare (rare : UniformSmall (flexMass hh S T (excess T.d L))) :
    UniformSmall (flexKI S hh T.player) :=
  (flex_iff pm pq room pL pos one T).mpr (flex_small_of_mass hh S T rare)

theorem flex_support (few : flexSupports hh S T (fun z k t ↦
      Screen.Accept k (T.d z).2.2.1.val t → FilterBook.price k (T.d z).2.2.1 t ≤ L z)) :
    UniformSmall (flexKI S hh T.player) := by
  apply flex_rare pm pq room pL pos one T
  have eq : excess T.d L = exceptFor (exceptFor (excess T.d L)) := by
    funext z k t; exact propext not_not.symm
  rw [eq]
  apply flex_mass_zero hh S T
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

end

section
variable (one : RawOne S m (expanded m q)) (A : RawCase P bits m q)
include one

theorem raw_entries : Entries (rawRows (L := L) hh S A.d A.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  intro w d
  have tiny := one _ (raw_fast S.fill w A.d d pm pq pL A.fast)
  simpa only [Phase.Private.raw_eq,magnitude,raw_total hh S room w A.d d A.before] using tiny

include pos

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (excess A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq,← raw_rest]
  exact Entries.iff pq pL pos (raw_entries pm pq room pL one A)
    (Disclosure.raw_capped hh S A.player) (raw_decompose hh S A.d L A.before)

theorem raw_rare (rare : UniformSmall (rawMass hh S A (excess A.d L))) :
    UniformSmall (rawKI S hh A.player q) :=
  (raw_iff pm pq room pL pos one A).mpr (raw_small_of_mass hh S A rare)

theorem raw_support (few : rawSupports hh S A (fun z k t ↦
      Screen.Accept k (A.d z).2.2.1.val t → FilterBook.price k (A.d z).2.2.1 t ≤ L z)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply raw_rare pm pq room pL pos one A
  have eq : excess A.d L = exceptFor (exceptFor (excess A.d L)) := by
    funext z k t; exact propext not_not.symm
  rw [eq]
  apply raw_mass_zero hh S A
  intro z k low high b ω hit
  exact hit.2.not_ge (few z k low high b ω hit.1)

end

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
