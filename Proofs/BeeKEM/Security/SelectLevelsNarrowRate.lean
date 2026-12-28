module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (b k : Nat) (hb : 0 < b) (pos : 0 < k)

include hb pos

theorem event (i : Slot q) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (e : Bool) :
    D.derivedEvent f (fun x ↦ outer fill b k i (B x)) (min b k) e =
      D.derivedEvent f (fun x ↦ player fill (i.val+1) b (B x)) k e := by
  unfold outer
  rw [LateKeys.event,LateKeys.size_event]
  ext ω
  exact score fill (i.val+1) b k hb pos D f ω (fun _ ↦ e) (B ω.1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (i : Slot q)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ outer fill b k i (A ids)) (min b k) =
      Derived.rate hh K e enc decode S (fun ids ↦ player fill (i.val+1) b (A ids)) k := by
  funext x
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event fill b k hb pos i (generate m q h hh K e) (Derived.transform enc decode)
      (fun u ↦ A (Derived.tags u)) x)

theorem raw_rate (A : Veil.Player (User m) P n) :
    Plain.rate (q := q) hh K e S (outer fill b k i A) (min b k) =
      Plain.rate (q := q) hh K e S (player fill (i.val+1) b A) k := by
  funext x
  have eq := event fill b k hb pos i (generate m q h hh K e) Data.unchanged (fun _ ↦ A) x
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
