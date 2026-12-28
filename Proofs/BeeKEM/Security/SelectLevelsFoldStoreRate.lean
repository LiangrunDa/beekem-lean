module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable (fill : P.SK) {a : Target.Choice m q}

theorem events (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (b : Bool)
    (screen : Screens p k a.2.2.1 F) (pos : 0 < k) (ok : ∀ x, Target.Before a (B x)) :
    D.derivedEvent f (fun x ↦ Instant.regular fill p k F (B x)) 1 b =
      D.derivedEvent f (fun x ↦ EndFilter.wrap F (B x)) k b := by
  ext ω
  exact run fill D f ω (fun _ ↦ b) screen pos (ok ω.1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m Q) (screen : Screens p k a.2.2.1 F)
    (pos : 0 < k) (ok : ∀ tags, Target.Before a (A tags)) :
    Derived.rate hh K e enc decode S (fun tags ↦ Instant.player fill p k F (A tags)) 1 =
      Derived.rate hh K e enc decode S (fun tags ↦ EndFilter.wrap F (A tags)) k := by
  rw [Instant.flex_rate]
  funext b
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n)))
    (events fill (generate m Q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) b screen pos (fun _ ↦ ok _))

theorem raw_rate (A : Veil.Player (User m) P n) (screen : Screens p k a.2.2.1 F)
    (pos : 0 < k) (ok : Target.Before a A) :
    Plain.rate (q := Q) hh K e S (Instant.player fill p k F A) 1 =
      Plain.rate (q := Q) hh K e S (EndFilter.wrap F A) k := by
  rw [Instant.raw_rate]
  funext b
  have eq := events fill (generate m Q h hh K e) Data.unchanged (fun _ ↦ A) b screen pos (fun _ ↦ ok)
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m Q h) (uniform n))) eq

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
