module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat)

theorem size_event (i : Slot q) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player (User m) P n) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill (allow k i) (B x)) k b =
      D.derivedEvent f (fun x ↦ sanitize fill (i.val+1) (B x)) k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true)
    (size_run fill D f k ω (fun _ ↦ b) i (B ω.1)))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (i : Slot q)

theorem flex_size_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ player fill (allow k i) (A ids)) k =
      Derived.rate hh K e enc decode S (fun ids ↦ sanitize fill (i.val+1) (A ids)) k := by
  funext c
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (size_event fill k i (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) c)

theorem raw_size_rate (A : Veil.Player (User m) P n) :
    Plain.rate (q := q) hh K e S (player fill (allow k i) A) k =
      Plain.rate (q := q) hh K e S (sanitize fill (i.val+1) A) k := by
  funext c
  have eq := size_event fill k i (generate m q h hh K e) Data.unchanged (fun _ ↦ A) c
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
