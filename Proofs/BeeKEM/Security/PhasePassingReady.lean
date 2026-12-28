module

public import Proofs.BeeKEM.Security.PhasePassingCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Passing

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge Common.Pack

variable {P : Suite} {Ω : Type} {n h : Nat} {A : Wide.Player P n m}

theorem Allowed.cover (ok : Allowed A) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))
    (yes : ((D.derived f).game.run A k w ω).guess = true) (i : Wide.Slot q) :
    (menu m q).CoversRequired k i ((D.derived f).game.run A k w ω) :=
  (ok.log _ _ _ _ yes).cover (serial_derived D f A k w ω)
    (Timing.actual_derived D k ω w A f) k i

def plan (m q k : Nat) := (menu m q).byRequired k

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat)

theorem ready (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Allowed A) (x : Draw P m q h) :
    Ready (plan m q k) hh K e f A k x := by
  apply Select.Menu.ready_of_required _ _ _ _ _ _ _ _ limit room
  intro i y good
  exact ok.cover _ _ _ _ _ good.1.2 i

open MeasureTheory Batch.Path

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem original (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Allowed A) : Original (plan m q k) hh K e S A k :=
  ae_of_all _ fun x ↦ ready hh K e _ k limit room ok x

theorem scope {B : Derived.Tagged P n m q} (limit : ∀ t, Game.QueryBound (B t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (ok : ∀ t, Allowed (B t)) :
    Scope (plan m q k) hh K e f S B k :=
  ae_of_all _ fun x ↦ ready hh K e f k (limit _) room (ok _) x

end Passing
end Proofs.BeeKEM.Security.Live.Phase
