module

public import Proofs.BeeKEM.Security.SelectLevelsCollectCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat) (pos : 0 < k)
include pos

theorem event (i : Slot q) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (e : Bool)
    (ok : ∀ x, LateKeys.Ceiling (i.val+1) (B x)) :
    D.derivedEvent f (fun x ↦ outer fill k i (B x)) 1 e =
      D.derivedEvent f (fun x ↦ player fill (i.val+1) (B x)) k e := by
  unfold outer
  rw [LateKeys.event,LateKeys.size_event]
  ext ω
  exact (drop_cap fill k (i.val+1) D f ω (fun _ ↦ e) pos (B ω.1)).trans
    (score fill (i.val+1) D f k ω (fun _ ↦ e) pos (ok ω.1))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (i : Slot q)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q)
    (ok : ∀ ids, LateKeys.Ceiling (i.val+1) (A ids)) :
    Derived.rate hh K e enc decode S (fun ids ↦ outer fill k i (A ids)) 1 =
      Derived.rate hh K e enc decode S (fun ids ↦ player fill (i.val+1) (A ids)) k := by
  funext x
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event fill k pos i (generate m q h hh K e) (Derived.transform enc decode)
      (fun u ↦ A (Derived.tags u)) x (fun u ↦ ok (Derived.tags u)))

theorem raw_rate (A : Veil.Player (User m) P n) (ok : LateKeys.Ceiling (i.val+1) A) :
    Plain.rate (q := q) hh K e S (outer fill k i A) 1 =
      Plain.rate (q := q) hh K e S (player fill (i.val+1) A) k := by
  funext x
  have eq := event fill k pos i (generate m q h hh K e) Data.unchanged (fun _ ↦ A) x (fun _ ↦ ok)
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
