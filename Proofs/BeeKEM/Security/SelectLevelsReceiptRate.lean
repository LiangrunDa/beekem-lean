module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptOuter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (p : Instant.Rule (User m)) (b : Bool)

def event (A : Ω → Player (User m) P n) : Set (Coins Ω (Bits n)) :=
  {ω | Instant.Accept p (run D f p (A ω.1) (fun _ ↦ b) ω)}

theorem replay_event (A : Ω → Player (User m) P n) :
    event D f p b A = D.derivedEvent f (fun x ↦ replay p (A x)) 1 b := by
  ext ω
  exact replayed D f ω (fun _ ↦ b) p (A ω.1)

theorem convert_event (B : Ω → Veil.Player (User m) P n) (ok : ∀ x, Instant.Strict p (B x)) :
    event D f p b (fun x ↦ convert (B x)) = D.derivedEvent f B 1 b := by
  ext ω
  exact converted D f ω (fun _ ↦ b) (ok ω.1)

theorem measurable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (A : Ω → Player (User m) P n) : MeasurableSet (event D f p b A) := by
  rw [replay_event]
  exact Endpoint.measurable D f (fun x ↦ replay p (A x)) 1 (fun _ ↦ Game.Accept 1 true) b

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK)

noncomputable def flex (T : Players P m n q) : Bool → ℝ :=
  fun bit ↦ (law (draws S m q h) (uniform n)).real
    (event (generate m q h hh K e) (Derived.transform enc decode) p bit
      (fun x ↦ T (Derived.tags x)))

noncomputable def raw (q : Nat) (A : Player (User m) P n) : Bool → ℝ :=
  fun bit ↦ (law (draws S m q h) (uniform n)).real
    (event (generate m q h hh K e) Data.unchanged p bit (fun _ ↦ A))

theorem flex_convert (T : Derived.Tagged P n m q) (ok : ∀ ids, Instant.Strict p (T ids)) :
    flex p S hh K e enc decode (fun ids ↦ convert (T ids)) =
      Derived.rate hh K e enc decode S T 1 := by
  funext bit
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (convert_event (generate m q h hh K e) (Derived.transform enc decode) p bit
      (fun x ↦ T (Derived.tags x)) (fun _ ↦ ok _))

theorem raw_convert (q : Nat) (A : Veil.Player (User m) P n) (ok : Instant.Strict p A) :
    raw p S hh K e q (convert A) = Plain.rate (q := q) hh K e S A 1 := by
  funext bit
  have eq := convert_event (generate m q h hh K e) Data.unchanged p bit (fun _ ↦ A) (fun _ ↦ ok)
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

theorem flex_replay (T : Players P m n q) :
    flex p S hh K e enc decode T =
      Derived.rate hh K e enc decode S (fun ids ↦ replay p (T ids)) 1 := by
  funext bit
  exact congrArg (Measure.real (law (draws S m q h) (uniform n)))
    (replay_event (generate m q h hh K e) (Derived.transform enc decode) p bit
      (fun x ↦ T (Derived.tags x)))

theorem raw_replay (q : Nat) (A : Player (User m) P n) :
    raw p S hh K e q A = Plain.rate (q := q) hh K e S (replay p A) 1 := by
  funext bit
  have eq := replay_event (generate m q h hh K e) Data.unchanged p bit (fun _ ↦ A)
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws S m q h) (uniform n))) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
