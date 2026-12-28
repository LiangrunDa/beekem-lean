module

public import Proofs.BeeKEM.Security.SelectLevelsJournalScript

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement

variable {U R Ω : Type} [DecidableEq U] {k : Nat}

abbrev names (m q h : Nat) := Header.labels (Address m q h)

def embed (m q h : Nat) : (names m q h).SK ↪ Bits 0 :=
  ⟨fun _ _ ↦ false,fun _ _ _ ↦ rfl⟩

def draw (m q h : Nat) : Draw (names m q h) m q h :=
  ⟨fun a ↦ (a,()),fun _ ↦ ((Wide.init 0,Wide.init 0,()),fun _ ↦ (fun _ ↦ (),fun _ ↦ ()))⟩

theorem injective (m q h : Nat) : Function.Injective (Wide.table (draw m q h)) :=
  fun _ _ eq ↦ eq

theorem real (hh : 0 < h) (room : Nat.clog 2 (q+2) < h) (k : Nat)
    (rs : List (Request (User m))) (b : Bool) (le : rs.length ≤ q+1) :
    RealLog q hh k (output rs b) := by
  let x := draw m q h
  let y : Nat → Bits 0 := fun _ _ ↦ false
  let w := fun _ : Nat ↦ false
  let D := generate m q h hh (Header.keys (Address m q h)) (embed m q h)
  rw [← replay D Data.unchanged k (x,y) w rs b]
  exact .mk _ _ _ _ _ _ _ (fun _ ↦ (bound _ _).mono le) room (injective m q h)

theorem derived (hh : 0 < h) (room : Nat.clog 2 (q+2) < h)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (B : Player P n m)
    (limit : Game.QueryBound B (q+1)) :
    RealLog q hh k (Public.visible ((D.derived f).game.run B k w ω)) := by
  obtain ⟨rs,len,eq⟩ := extract D f k ω w B
  rw [eq]
  exact real hh room k rs _ (len.trans_le (limit.length _ _ _ _))

theorem endpoint (hh : 0 < h) (room : Nat.clog 2 (q+2) < h)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (limit : ∀ x, Game.QueryBound (B x) (q+1))
    (k : Nat) (b : Bool) (ω : Coins Ω (Bits n)) :
    RealLog q hh k (Endpoint.run D f B k b ω) :=
  derived hh room D f k ω (fun _ ↦ b) _ (limit ω.1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script
