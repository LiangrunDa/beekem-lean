module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Common.Route (Tags Full)

structure Opening (P : Suite) (m : Nat) where
  founder : User m
  plan : Policy P founder
  vote : Bool → Bool

namespace Opening

variable (b : Opening P m) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1))
    (f : Transform (Draw P m q h) (n+1)) (k : Nat)

def Fits (q : Nat) := Warm.Fits q b.plan

def act (n : Nat) := player n b.plan b.vote

def route (w : Common.Route.Adaptive.Inputs P m q h) := choose hh k b.plan w

theorem limit (fit : b.Fits q) (n : Nat) : Game.QueryBound (b.act n) (q+1) :=
  bound b.vote b.plan fit n

theorem aligned (fit : b.Fits q) (x : Draw P m q h) (valid : Wide.Valid K x)
    (w : Nat → Bool) (t : Nat → Bits (n+1)) :
    let D := generate m q h hh K e
    let i := b.route hh k (Common.Route.Adaptive.tape x)
    Range i.founder i.early i.more ((D.derived f).game.run (b.act n) k w (x,t)) := by
  let D := generate m q h hh K e
  let z := selected (D.publicInputs x) k b.plan
  have enough : z.stage.budget ≤ q := covered _ _ _ fit
  have fixed := (z.stage.policy P n b.vote enough).range D f x t w k
  have seen : Range z.window.founder z.window.early z.window.more
      (Public.visible ((D.derived f).game.run (b.act n) k w (x,t))) := by
    rw [act, same_run k b.vote D f x t w b.plan fit]
    exact ⟨fixed.active,fixed.between,fixed.recover⟩
  dsimp only [route]
  rw [choose_eq hh k b.plan K e x valid]
  exact ⟨seen.active,seen.between,seen.recover⟩

theorem local_choice (fit : b.Fits q) (s : Fin 1) :
    Common.Route.Adaptive.Local (Common.Route.branch (Window.design q k) s)
      (b.route (h := h) hh k) :=
  Warm.local_choice hh k b.plan fit s

end Opening

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1))
    (f : Transform (Draw P m q h) (n+1)) (k : Nat)
    {S : Sources P Unit} (v : Two.Consistent S K)

include v

theorem flex_full (openings : Tags P q → Opening P m) (fit : ∀ ids, (openings ids).Fits q) :
    Full (Common.Route.Adaptive.tagged (fun ids ↦ (openings ids).route hh k))
      (Window.design q k) (generate m q h hh K e) f (fun ids ↦ (openings ids).act n) S := by
  apply Roster.full k S _ f (fun ids ↦ (openings ids).limit (fit ids) n)
  exact (Wide.valid S m q h v).mono fun x valid y _ ↦
    (openings (Derived.tags x)).aligned hh K e f k (fit _) x valid _ y

theorem raw_full (b : Opening P m) (fit : b.Fits q) :
    Full (Common.Route.Adaptive.select (b.route hh k))
      (Window.design q k) (generate m q h hh K e) Data.unchanged (fun _ ↦ b.act n) S :=
  flex_full hh K e Data.unchanged k v (fun _ ↦ b) (fun _ ↦ fit)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
