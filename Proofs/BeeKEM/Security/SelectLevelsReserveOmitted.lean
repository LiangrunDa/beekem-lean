module

public import Proofs.BeeKEM.Security.SelectLevelsReserveZero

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

def omitted (a : Target.Selectors m q) (E : Menus m q) : PublicEvent m :=
  fun z k ↦ Reserve.miss (E z) k (a z).2.2.1

theorem fixed_mean (z : Nat) (u : Fin (Phase.Private.count (fun _ ↦ 0) z) → ℝ) :
    mean u = u ⟨0,by exact Nat.zero_lt_one⟩ := by
  have once (v : Fin 1 → ℝ) : mean v = v 0 := by
    simp only [mean,Fin.sum_univ_one,Nat.cast_one,div_one]
  exact once u

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_rest (T : FlexCase P bits m q) (E : Menus m q) :
    flexRest hh S T.d T.player E = flexEvent hh S T (omitted T.d E) := by
  funext z k
  rw [flexRest,fixed_mean]
  rfl

theorem raw_rest (A : RawCase P bits m q) (E : Menus m q) :
    rawRest hh S A.d A.player E = rawEvent hh S A (omitted A.d E) := by
  funext z k
  rw [rawRest,fixed_mean]
  rfl

variable {hh S}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

include pm pq room

section
variable (one : FlexOne S m (expanded m q)) (T : FlexCase P bits m q) {E : Menus m q} (few : Short E)
include one few

theorem flex_event :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (omitted T.d E)) := by
  rw [← flex_rest]
  exact flex_iff pm pq room one T few

theorem flex_rare (rare : UniformSmall (flexMass hh S T (omitted T.d E))) :
    UniformSmall (flexKI S hh T.player) :=
  (flex_event pm pq room one T few).mpr (flex_small_of_mass hh S T rare)

theorem flex_support (ok : flexSupports hh S T (exceptFor (omitted T.d E))) :
    UniformSmall (flexKI S hh T.player) := by
  apply flex_rare pm pq room one T few
  have eq : exceptFor (exceptFor (omitted T.d E)) = omitted T.d E := by
    funext z k t; exact propext not_not
  have zero := flex_mass_zero hh S T ok
  rwa [eq] at zero

end

section
variable (one : RawOne S m (expanded m q)) (A : RawCase P bits m q) {E : Menus m q} (few : Short E)
include one few

theorem raw_event :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (omitted A.d E)) := by
  rw [← raw_rest]
  exact raw_iff pm pq room one A few

theorem raw_rare (rare : UniformSmall (rawMass hh S A (omitted A.d E))) :
    UniformSmall (rawKI S hh A.player q) :=
  (raw_event pm pq room one A few).mpr (raw_small_of_mass hh S A rare)

theorem raw_support (ok : rawSupports hh S A (exceptFor (omitted A.d E))) :
    UniformSmall (rawKI S hh A.player q) := by
  apply raw_rare pm pq room one A few
  have eq : exceptFor (exceptFor (omitted A.d E)) = omitted A.d E := by
    funext z k t; exact propext not_not
  have zero := raw_mass_zero hh S A ok
  rwa [eq] at zero

end

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
