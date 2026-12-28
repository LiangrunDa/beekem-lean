module

public import Proofs.BeeKEM.Security.SelectLevelsVetoEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

theorem difference {x y z : Bool → ℝ} (eq : ∀ b, x b = y b + z b) :
    diff x = diff y + diff z := by
  rw [diff,diff,diff,eq,eq]
  ring

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (p : Check (User m) (Response (User m) P n) σ) (k : Nat)

def tagged (p : Check (User m) (Response (User m) P n) σ) (keep : Bool)
    (T : Actor.Tagged P m n q σ) : Actor.Tagged P m n q (Bool × σ) :=
  fun ids ↦ ⟨machine (T ids).value p keep,(T ids).steps+3⟩

theorem flex_rate (enc : P.DK → Bits n) (decode : Bits n → P.SK) (T : Actor.Tagged P m n q σ) :
    diff (Derived.rate hh K e enc decode S (Actor.select T) k) =
      diff (Derived.rate hh K e enc decode S (Actor.select (tagged p true T)) k) +
      diff (Derived.rate hh K e enc decode S (Actor.select (tagged p false T)) k) := by
  apply difference
  intro b
  exact mass (generate m q h hh K e) (Derived.transform enc decode)
    (fun x ↦ (T (Derived.tags x)).value) (fun _ ↦ p) (q+1) k b (law (draws S m q h) (uniform n))

theorem raw_rate (q : Nat) (A : Actor.Code P m n σ) :
    diff (Plain.rate (q := q) hh K e S (A.player (q+1)) k) =
      diff (Plain.rate (q := q) hh K e S ((machine A p true).player (q+1)) k) +
      diff (Plain.rate (q := q) hh K e S ((machine A p false).player (q+1)) k) := by
  apply difference
  intro b
  have eq := mass (generate m q h hh K e) Data.unchanged (fun _ ↦ A) (fun _ ↦ p)
    (q+1) k b (law (draws S m q h) (uniform n))
  unfold part Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
