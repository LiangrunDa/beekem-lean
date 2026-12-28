module

public import Proofs.BeeKEM.Security.SelectLevelsVeilCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (p : Plan U) (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Player U P n) (k : Nat) (b : Bool)

theorem event :
    D.derivedEvent f (fun x ↦ guard p k (B x)) k b =
      D.derivedEvent f (fun x ↦ limit p (B x)) k b := by
  ext ω
  exact score p k D f ω (fun _ ↦ b) (B ω.1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (p : Plan (User m))

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ guard p k (A ids)) k =
      Derived.rate hh K e enc decode S (fun ids ↦ limit p (A ids)) k := by
  funext c
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event p (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k c)

theorem raw_rate (q : Nat) (A : Player (User m) P n) :
    Plain.rate (q := q) hh K e S (guard p k A) k =
      Plain.rate (q := q) hh K e S (limit p A) k := by
  funext c
  have eq := event p (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k c
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
