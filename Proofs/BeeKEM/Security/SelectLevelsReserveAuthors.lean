module

public import Proofs.BeeKEM.Security.SelectLevelsReserveLists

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

namespace Forecast

open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_crowd_eq (T : FlexCase P bits m q) (r : Nat) :
    flexEvent hh S T (wrong T.d (zeros m q) r) = flexEvent hh S T (crowded T.d r) := by
  funext z k
  simp only [flexEvent,diff,Groups.originalRate,crowded_run]

theorem raw_crowd_eq (A : RawCase P bits m q) (r : Nat) :
    rawEvent hh S A (wrong A.d (zeros m q) r) = rawEvent hh S A (crowded A.d r) := by
  funext z k
  simp only [rawEvent,diff,Groups.originalRate,crowded_run]

variable {hh S}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
include pm pq room

section
variable (one : FlexOne S m (expanded m q)) (T : FlexCase P bits m q)
include one

theorem flex_wrong {p : Lists m q} (fit : Feasible p) (r : Nat) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (wrong T.d p r)) := by
  rw [wrong_eq]
  exact flex_event pm pq room one T (fit.short pm pq r)

theorem flex_crowd (r : Nat) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (crowded T.d r)) := by
  rw [← flex_crowd_eq]
  exact flex_wrong pm pq room one T (feasible_zero m q) r

theorem flex_authors (r : Nat)
    (few : flexSupports hh S T (fun z k t ↦
      Screen.Accept k (T.d z).2.2.1.val t → (Participation.authors (T.d z).2.2.1 t).card ≤ r)) :
    UniformSmall (flexKI S hh T.player) := by
  apply (flex_crowd pm pq room one T r).mpr
  apply flex_small_of_mass hh S T
  have eq : crowded T.d r = exceptFor (exceptFor (crowded T.d r)) := by
    funext z k t; exact propext not_not.symm
  rw [eq]
  apply flex_mass_zero hh S T
  intro z k pos cap b ω hit
  exact hit.2.not_ge (few z k pos cap b ω hit.1)

end

section
variable (one : RawOne S m (expanded m q)) (A : RawCase P bits m q)
include one

theorem raw_wrong {p : Lists m q} (fit : Feasible p) (r : Nat) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (wrong A.d p r)) := by
  rw [wrong_eq]
  exact raw_event pm pq room one A (fit.short pm pq r)

theorem raw_crowd (r : Nat) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (crowded A.d r)) := by
  rw [← raw_crowd_eq]
  exact raw_wrong pm pq room one A (feasible_zero m q) r

theorem raw_authors (r : Nat)
    (few : rawSupports hh S A (fun z k t ↦
      Screen.Accept k (A.d z).2.2.1.val t → (Participation.authors (A.d z).2.2.1 t).card ≤ r)) :
    UniformSmall (rawKI S hh A.player q) := by
  apply (raw_crowd pm pq room one A r).mpr
  apply raw_small_of_mass hh S A
  have eq : crowded A.d r = exceptFor (exceptFor (crowded A.d r)) := by
    funext z k t; exact propext not_not.symm
  rw [eq]
  apply raw_mass_zero hh S A
  intro z k pos cap b ω hit
  exact hit.2.not_ge (few z k pos cap b ω hit.1)

end

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
