module

public import Proofs.BeeKEM.Security.SelectLevelsReserveDiff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
    (k : Nat) (L : Finset (Plan m q))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
variable {a : Target.Choice m q}

theorem flex_sum (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) (before : ∀ ids, Target.Before a (A ids))
    (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    diff (Derived.rate hh K e enc decode S A k) -
      rest hh K e (Derived.transform enc decode) k A a.2.2.1 S L =
    ∑ d ∈ L, diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part d k a.2.2.1 (A ids)) k) :=
  difference hh K e (Derived.transform enc decode) k A S L before lim

theorem raw_sum (A : Veil.Player (User m) P n) (before : Target.Before a A)
    (lim : Game.QueryBound A (q+1)) :
    diff (Plain.rate (q := q) hh K e S A k) -
      rest hh K e Data.unchanged k (fun _ ↦ A) a.2.2.1 S L =
    ∑ d ∈ L, diff (Plain.rate (q := q) hh K e S (part d k a.2.2.1 A) k) := by
  have eq := difference hh K e Data.unchanged k (fun _ ↦ A) S L
    (fun _ ↦ before) (fun _ ↦ lim)
  unfold event Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
