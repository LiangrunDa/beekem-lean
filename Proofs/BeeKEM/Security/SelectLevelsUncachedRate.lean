module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat)

theorem final_event (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Veil.Player U P n)
    (lim : ∀ x, Game.QueryBound (B x) q) (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill c k q (B x)) k b =
      D.derivedEvent f B k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (finish fill c D f k ω (fun _ ↦ b) (lim ω.1)))

theorem base_event (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Veil.Player U P n)
    (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill c k 0 (B x)) k b =
      D.derivedEvent f (fun x ↦ Collect.player fill c (B x)) k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (start fill c D f k ω (fun _ ↦ b) (B ω.1)))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit) (k : Nat)

theorem flex_finish (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    Derived.rate hh K e enc decode S (fun ids ↦ player fill c k (q+1) (A ids)) k =
      Derived.rate hh K e enc decode S A k := by
  funext bit
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (final_event fill c (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) (fun _ ↦ lim _) k bit)

theorem raw_finish (A : Veil.Player (User m) P n) (lim : Game.QueryBound A (q+1)) :
    Plain.rate (q := q) hh K e S (player fill c k (q+1) A) k =
      Plain.rate (q := q) hh K e S A k := by
  funext bit
  have eq := final_event fill c (generate m q h hh K e) Data.unchanged (fun _ ↦ A) (fun _ ↦ lim) k bit
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

theorem flex_start (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ player fill c k 0 (A ids)) k =
      Derived.rate hh K e enc decode S (fun ids ↦ Collect.player fill c (A ids)) k := by
  funext bit
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (base_event fill c (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k bit)

theorem raw_start (A : Veil.Player (User m) P n) :
    Plain.rate (q := q) hh K e S (player fill c k 0 A) k =
      Plain.rate (q := q) hh K e S (Collect.player fill c A) k := by
  funext bit
  have eq := base_event fill c (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k bit
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
