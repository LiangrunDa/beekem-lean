module

public import Proofs.BeeKEM.Security.SelectLevelsSummitEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (k : Nat)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    diff (Derived.rate hh K e enc decode S A k) =
      ∑ i : Slot q, diff (Derived.rate hh K e enc decode S
        (fun ids ↦ part (i.val+1) (A ids)) k) :=
  difference (generate m q h hh K e) (Derived.transform enc decode)
    (fun x ↦ A (Derived.tags x)) k (law (draws S m q h) (uniform n)) (fun _ ↦ lim _)

theorem raw_rate (q : Nat) (A : Veil.Player (User m) P n) (lim : Game.QueryBound A (q+1)) :
    diff (Plain.rate (q := q) hh K e S A k) =
      ∑ i : Slot q, diff (Plain.rate (q := q) hh K e S (part (i.val+1) A) k) := by
  have eq := difference (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k
    (law (draws S m q h) (uniform n)) (fun _ ↦ lim)
  unfold event Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
