module

public import Proofs.BeeKEM.Security.SelectLevelsSeparate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Lineage

open Origin

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h)
    (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "T" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "E" => Evidence.observe k T (HeaderLog.equalities (table x))

theorem aligned : Roster.Aligned V (V).net.dag (T).log := by
  have log := Roster.aligned_derived (D) k (x,y) w B f
  dsimp only at log
  rw [log.graph]
  exact log

theorem views : ∀ b s, Query.compromise b s ∈ (T).log → s ⊆ (V).seen ∧ (V).net.dag.Closed s := by
  rw [Data.adapt_run,Data.adapt_final]
  exact fun _ _ ↦ Archive.view_of_compromise (D) k (x,y) w _

theorem update (up : IsUpdate (T).log (i.val+1)) :
    i.val+1 ∈ (V).seen ∧ ∃ u τ, (V).ops (i.val+1) = .update u τ := by
  obtain ⟨u,logged⟩ := up
  obtain ⟨inside,τ,act⟩ := update_of_log (aligned hh K e f k x y w B) (Nat.succ_pos _) logged
  exact ⟨inside,u,τ,act⟩

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem full_iff_possible (up : IsUpdate (T).log (i.val+1)) :
    (E).full i = true ↔ Possible x V (i.val+1) (T).log k := by
  obtain ⟨inside,u,τ,act⟩ := update hh K e f k x y w B i up
  have test := Evidence.actual_full_iff hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x)) inside act
  rw [slot_number] at test
  constructor
  · intro full
    refine ⟨(E).optimal,?_,?_⟩
    · rw [slot_number,Evidence.full_keep _ _ full]
    exact (Evidence.actual_valid hh K e f k x y w B limit room
      (HeaderLog.equalities_faithful (table x))).mp (E).optimal_valid
  rintro ⟨M,deep,src,free⟩
  rw [slot_number] at deep
  exact test.mpr ⟨M,src,free,((allocated_derived hh K e f k x y w B limit room).row
    _ inside _ _ act).1.trans_le deep⟩

theorem plan_valid_iff (up : IsUpdate (T).log (i.val+1)) :
    (E).Valid (plan q hh (V) (i.val+1)) ↔ Separate (V) (i.val+1) (T).log k := by
  obtain ⟨inside,u,τ,act⟩ := update hh K e f k x y w B i up
  have ok := allocated_derived hh K e f k x y w B limit room
  rw [Evidence.actual_valid hh K e f k x y w B limit room (HeaderLog.equalities_faithful (table x)),
    and_iff_right (sources ok inside act)]
  exact wallet_iff ok inside act (aligned hh K e f k x y w B) (views hh K e f k x y w B)

theorem full_of_separate (up : IsUpdate (T).log (i.val+1))
    (sep : Separate (V) (i.val+1) (T).log k) : (E).full i = true := by
  obtain ⟨inside,u,τ,act⟩ := update hh K e f k x y w B i up
  exact (full_iff_possible hh K e f k x y w B i limit room up).mpr
    (possible (allocated_derived hh K e f k x y w B limit room) inside act
      (aligned hh K e f k x y w B) (views hh K e f k x y w B) sep)

theorem full_iff_separate (up : IsUpdate (T).log (i.val+1))
    (inj : Function.Injective (table x)) :
    (E).full i = true ↔ Separate (V) (i.val+1) (T).log k := by
  obtain ⟨inside,u,τ,act⟩ := update hh K e f k x y w B i up
  exact (full_iff_possible hh K e f k x y w B i limit room up).trans
    (possible_iff (allocated_derived hh K e f k x y w B limit room) inside act
      (aligned hh K e f k x y w B) (views hh K e f k x y w B) inj)

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
