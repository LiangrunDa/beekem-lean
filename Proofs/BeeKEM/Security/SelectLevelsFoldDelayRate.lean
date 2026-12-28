module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayExecute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

theorem event (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (k d : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ player d (B x)) k b =
      D.derivedEvent f B k b := by
  ext ω
  exact accept D f k ω (fun _ ↦ b) d (B ω.1) true

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {h : Nat} (S : Sources P Unit) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (B : Derived.Tagged P n m q) (k d : Nat) :
    Derived.rate hh K e enc decode S (fun tags ↦ player d (B tags)) k =
      Derived.rate hh K e enc decode S B k := by
  funext b
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (event (generate m q h hh K e) (Derived.transform enc decode)
      (fun x ↦ B (Derived.tags x)) k d b)

theorem raw_rate (B : Veil.Player (User m) P n) (k d : Nat) :
    Plain.rate (q := q) hh K e S (player d B) k =
      Plain.rate (q := q) hh K e S B k := by
  funext b
  have eq := event (generate m q h hh K e) Data.unchanged (fun _ ↦ B) k d b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
