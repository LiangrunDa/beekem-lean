module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSlope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Batch.Path
open Groups (originalRate publicRate)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

local notation "side" r => mask fill k A i r

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

theorem raw_value (B : Veil.Player (User m) P n) (r : Nat) :
    value hh K e fill Data.unchanged k (fun _ ↦ B) i S r =
      diff (Plain.rate (q := q) hh K e S (player fill (i.val+1) k r B) k) := by
  unfold value Data.derivedEvent
  simp only [Data.original]
  rfl

theorem flex_value (enc : P.DK → Bits n) (decode : Bits n → P.SK) (r : Nat) :
    value hh K e fill (Derived.transform enc decode) k A i S r =
      diff (Derived.rate hh K e enc decode S (side r) k) := rfl

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (lim : ∀ ids, Game.QueryBound (A ids) (q+1))
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ ids, Target.Before d (A ids))
include lim locked

theorem flat (r : Nat) (le : quota m i ≤ r) :
    value hh K e fill f k A i S r = value hh K e fill f k A i S (quota m i) := by
  induction r, le using Nat.le_induction with
  | base => rfl
  | succ r le ih =>
    have eq := above hh K e fill f k A i S lim r le
    rw [slope_eq hh K e fill f k A i S lim locked,sub_eq_zero] at eq
    exact eq.trans ih

theorem sum :
    ∑ b ∈ Finset.range (quota m i), slope hh K e fill f k A i S b =
      value hh K e fill f k A i S (q+1) - value hh K e fill f k A i S 0 := by
  simp only [slope_eq hh K e fill f k A i S lim locked]
  rw [Finset.sum_range_sub,flat hh K e fill f k A i S lim locked (q+1)
    ((quota_le m i).trans (by omega))]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
