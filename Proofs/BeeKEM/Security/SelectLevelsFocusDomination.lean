module

public import Proofs.BeeKEM.Security.SelectLevelsFocusEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "prob" => originalRate hh K e f k A S

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem dominated_gap :
    Family.Spot.Dominated (localGap hh K e f k A S) (jointWeight hh K e f k A S) := by
  refine ⟨additive_gap hh K e f k A S,fun p ↦ ?_⟩
  refine le_trans ?_ (joint_compare hh K e f k A S p).1
  by_cases zero : n = 0
  · rw [localGap,diff_empty hh K e f k A S _ zero]
    simp
  simp only [Registration.active,ite_eq_right zero]
  exact diff_le_mass hh K e f k A S p

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_dominated (T : FlexCase P bits m q) (z k : Nat) :
    Spot.Dominated (flexScore hh S T z k) (flexLaw hh S T z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.dominated_gap (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)

theorem raw_dominated (A : RawCase P bits m q) (z k : Nat) :
    Spot.Dominated (rawScore hh S A z k) (rawLaw hh S A z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.dominated_gap (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
