module

public import Proofs.BeeKEM.Security.SelectLevelsFilterEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
variable (fill : P.SK) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    {L : Nat} (d : Fin (count q L)) (k : Nat) {Q : Nat} {a : Target.Choice m q}

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m Q) (pos : 0 < k) (ok : ∀ tags, Target.Before a (A tags)) :
    Derived.rate hh K e enc decode S (fun tags ↦ outer fill k a.2.2.1 d (A tags)) 1 =
      Derived.rate hh K e enc decode S (fun tags ↦ part k a.2.2.1 d (A tags)) k := by
  funext b
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n)))
    (outer_event fill (generate m Q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k b d pos (fun _ ↦ ok _))

theorem raw_rate (A : Veil.Player (User m) P n) (pos : 0 < k) (ok : Target.Before a A) :
    Plain.rate (q := Q) hh K e S (outer fill k a.2.2.1 d A) 1 =
      Plain.rate (q := Q) hh K e S (part k a.2.2.1 d A) k := by
  funext b
  have eq := outer_event fill (generate m Q h hh K e) Data.unchanged (fun _ ↦ A) k b d pos (fun _ ↦ ok)
  unfold event Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
