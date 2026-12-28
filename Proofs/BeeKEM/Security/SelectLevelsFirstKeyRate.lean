module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK)

theorem final_event (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Veil.Player U P n)
    (lim : ∀ x, Game.QueryBound (B x) q) (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill k q (B x)) k b =
      D.derivedEvent f B k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (finish fill D f k ω (fun _ ↦ b) (lim ω.1)))

theorem base_event (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Veil.Player U P n)
    (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ player fill k 0 (B x)) k b =
      D.derivedEvent f (fun x ↦ Redact.player fill (Veil.quiet U) (B x)) k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (start fill D f k ω (fun _ ↦ b) (B ω.1)))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit) (k : Nat)

theorem flex_finish (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) (lim : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    Derived.rate hh K e enc decode S (fun ids ↦ player fill k (q+1) (A ids)) k =
      Derived.rate hh K e enc decode S A k := by
  funext c
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (final_event fill (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) (fun _ ↦ lim _) k c)

theorem raw_finish (A : Veil.Player (User m) P n) (lim : Game.QueryBound A (q+1)) :
    Plain.rate (q := q) hh K e S (player fill k (q+1) A) k =
      Plain.rate (q := q) hh K e S A k := by
  funext c
  have eq := final_event fill (generate m q h hh K e) Data.unchanged (fun _ ↦ A) (fun _ ↦ lim) k c
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

theorem flex_start (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ player fill k 0 (A ids)) k =
      Derived.rate hh K e enc decode S (fun ids ↦ Redact.player fill (Veil.quiet _) (A ids)) k := by
  funext c
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (base_event fill (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ A (Derived.tags x)) k c)

theorem raw_start (A : Veil.Player (User m) P n) :
    Plain.rate (q := q) hh K e S (player fill k 0 A) k =
      Plain.rate (q := q) hh K e S (Redact.player fill (Veil.quiet _) A) k := by
  funext c
  have eq := base_event fill (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k c
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
