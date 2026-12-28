module

public import Proofs.BeeKEM.Security.SelectLevelsLatest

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

theorem review_actual (hit : Screen.Accept k i.val (T)) :
    Review (V) (i.val+1) (T).log k ↔ Separate (V) (i.val+1) (T).log k := by
  obtain ⟨inside,u,τ,act⟩ := update hh K e f k x y w B i hit.2.2
  have log := Roster.aligned_derived (D) k (x,y) w B f
  dsimp only at log
  have actual : Timing.Actual (V).net.dag (T).log := by
    rw [log.graph]
    exact Timing.actual_derived (D) k (x,y) w B f
  have safe : BeePred (V).net.dag k (T).log := by
    rw [log.graph]
    exact hit.1.1
  exact review_iff (aligned hh K e f k x y w B) (views hh K e f k x y w B)
    actual safe hit.2.1 inside act

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem plan_iff_review (hit : Screen.Accept k i.val (T)) :
    (E).Valid (plan q hh (V) (i.val+1)) ↔ Review (V) (i.val+1) (T).log k :=
  (plan_valid_iff hh K e f k x y w B i limit room hit.2.2).trans
    (review_actual hh K e f k x y w B i hit).symm

theorem full_of_review (hit : Screen.Accept k i.val (T))
    (check : Review (V) (i.val+1) (T).log k) : (E).full i = true :=
  full_of_separate hh K e f k x y w B i limit room hit.2.2
    ((review_actual hh K e f k x y w B i hit).mp check)

theorem full_iff_review (hit : Screen.Accept k i.val (T)) (inj : Function.Injective (table x)) :
    (E).full i = true ↔ Review (V) (i.val+1) (T).log k :=
  (full_iff_separate hh K e f k x y w B i limit room hit.2.2 inj).trans
    (review_actual hh K e f k x y w B i hit).symm

theorem full_of_latest (hit : Screen.Accept k i.val (T))
    (latest : Latest (V) (i.val+1) (T).log) : (E).full i = true :=
  full_of_review hh K e f k x y w B i limit room hit latest.review

end Lineage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
