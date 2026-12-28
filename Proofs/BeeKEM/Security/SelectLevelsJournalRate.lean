module

public import Proofs.BeeKEM.Security.SelectLevelsJournalReal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Agreement

variable {U R Ω : Type} [DecidableEq U] {k : Nat}

variable {H : Nat} {high : 0 < H}
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (limit : ∀ ids, Game.QueryBound (A ids) (q+1))
    (room : Nat.clog 2 (q+2) < H) {p r : Transcript (User m) → Prop}

local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))

include limit room

theorem rate (hh : 0 < h)
    (same : ∀ t, RealLog q high k t → (p t ↔ r t)) :
    Groups.originalRate hh K e f k A S (fun _ ↦ p) =
      Groups.originalRate hh K e f k A S (fun _ ↦ r) := by
  funext b
  unfold Groups.originalRate
  congr 1
  ext ω
  exact same _ (endpoint high room (generate m q h hh K e) f B
    (fun x ↦ limit (Derived.tags x)) k b ω)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem weight (hh : 0 < h)
    (sub : ∀ t, RealLog q high k t → p t → r t) :
    (jointWeight hh K e f k A S).value p ≤ (jointWeight hh K e f k A S).value r := by
  have yes (b : Bool) (ω : Coins (Draw P m q h) (Bits n)) := sub _
    (endpoint high room (generate m q h hh K e) f B (fun x ↦ limit (Derived.tags x)) k b ω)
  simp only [jointWeight,Concentration.both,Concentration.pair,Registration.active]
  split
  · exact le_rfl
  exact add_le_add (measure_mono fun ω ↦ yes true ω) (measure_mono fun ω ↦ yes false ω)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Script
