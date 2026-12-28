module

public import Proofs.BeeKEM.Security.SelectLevelsHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Groups Phase.Private.Single
variable (R : Nat) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

def pending (R k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ (Blocked k i t ∨ Crossed (serial m q) R k i t)

theorem pending_bounds {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    (log : Roster.Aligned v t.dag t.log) (hit : pending R k i t) (free : ¬ Blocked k i t) :
    2*R+4 ≤ t.log.length ∧ R ≤ (t.dag.past (i.val+1)).card ∧ R ≤ i.val := by
  have pair := hit.2.resolve_left free
  exact ⟨crossed_length hit.1 free pair,crossed_history log pair⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def crossingRate :=
  originalRate hh K e f k A S (fun _ ↦ pending R k i)

theorem rate_variations :
    rate (variations (serial m q) R) hh K e f k A i S = crossingRate R hh K e f k A i S := by
  have eq : rejected (variations (serial m q) R) k i = pending R k i :=
    funext fun _ ↦ propext (variations_rejected (serial m q) R)
  rw [rate,eq,crossingRate]

theorem short_rate (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (short : i.val < R ∨ q ≤ 2*R+2) :
    crossingRate R hh K e f k A i S = blockedRate hh K e f k A i S := by
  funext b
  unfold crossingRate blockedRate originalRate
  congr 1
  ext w
  let D := generate m q h hh K e
  let B := A (Derived.tags w.1)
  let t := Public.visible ((D.derived f).game.run B k (fun _ ↦ b) w)
  change pending R k i t ↔ Screen.Accept k i.val t ∧ Blocked k i t
  refine ⟨fun hit ↦ ⟨hit.1,by_contra fun free ↦ ?_⟩,fun hit ↦ ⟨hit.1,.inl hit.2⟩⟩
  have log := Roster.aligned_derived D k w (fun _ ↦ b) B f
  obtain ⟨len,_,early⟩ := pending_bounds R k i (t := t) log hit free
  have le : t.log.length ≤ q+1 := (limit _).length (D.derived f).game k (fun _ ↦ b) w
  omega

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
