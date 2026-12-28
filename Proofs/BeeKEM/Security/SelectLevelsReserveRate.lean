module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTagged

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

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
variable (fill : P.SK) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (d : Plan m q) (k : Nat) {Q : Nat} {a : Target.Choice m q}

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m Q) (pos : 0 < k) (ok : ∀ tags, Target.Before a (A tags)) :
    Derived.rate hh K e enc decode S (fun tags ↦ outer fill d k a.2.2.1 (A tags)) 1 =
      Derived.rate hh K e enc decode S (fun tags ↦ part d k a.2.2.1 (A tags)) k := by
  funext b
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n)))
    (outer_event fill d k (generate m Q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) b pos (fun _ ↦ ok _))

theorem raw_rate (A : Veil.Player (User m) P n) (pos : 0 < k) (ok : Target.Before a A) :
    Plain.rate (q := Q) hh K e S (outer fill d k a.2.2.1 A) 1 =
      Plain.rate (q := Q) hh K e S (part d k a.2.2.1 A) k := by
  funext b
  have eq := outer_event fill d k (generate m Q h hh K e) Data.unchanged (fun _ ↦ A) b pos (fun _ ↦ ok)
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
