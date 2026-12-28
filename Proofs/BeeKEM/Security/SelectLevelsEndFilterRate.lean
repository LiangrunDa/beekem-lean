module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
variable {U Y σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def scored (F : Test U) (k : Nat) (t : Transcript U) :=
  Game.Accept k true t ∧ (F t).value = true

omit [DecidableEq U] in
theorem scored_iff (F : Test U) (k : Nat) (t : Transcript U) :
    Game.Accept k true (accept F t) ↔ scored F k (Public.visible t) := by
  simp only [Game.Accept,accept,scored,Public.visible,Bool.and_eq_true,and_assoc]

theorem exact_event (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (F : Test (User m)) (k : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ wrap F (B x)) k b =
      Endpoint.actual D f B k (fun _ ↦ scored F k) b := by
  ext ω
  change Game.Accept k true ((D.derived f).game.run (wrap F (B ω.1)) k (fun _ ↦ b) ω) ↔ _
  rw [actual,scored_iff]
  rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (F : Test (User m)) (k : Nat)

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (A : Derived.Tagged P n m q) :
    Derived.rate hh K e enc decode S (fun ids ↦ wrap F (A ids)) k =
      Groups.originalRate hh K e (Derived.transform enc decode) k A S (fun _ ↦ scored F k) := by
  funext b
  change (law (draws S m q h) (uniform n)).real
    ((generate m q h hh K e).derivedEvent (Derived.transform enc decode)
      (fun x ↦ wrap F (A (Derived.tags x))) k b) = _
  rw [exact_event]
  rfl

theorem raw_rate (q : Nat) (A : Player P n m) :
    Plain.rate (q := q) hh K e S (wrap F A) k =
      Groups.originalRate (q := q) hh K e Data.unchanged k (fun _ ↦ A) S
        (fun _ ↦ scored F k) := by
  funext b
  have eq := exact_event (generate m q h hh K e) Data.unchanged (fun _ ↦ A) F k b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (fun E ↦ (law (draws S m q h) (uniform n)).real E) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
