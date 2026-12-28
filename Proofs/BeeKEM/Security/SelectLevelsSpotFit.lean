module

public import Proofs.BeeKEM.Security.SelectLevelsSpotSwitch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby.Deck

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Select.Meter (Classifier)
open Mixed (Seed)

variable {L W R : Nat} {C : Deck m q h L} {ref : Fin W → Seed m q h}
    (rich : C.Rich ref R)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

include rich

theorem switched_iff (test : Transcript (User m) → Tick Bool) (b : Bool) :
    (C.switched hh k R i test b).omitted hh k i x (tr) ↔
      excluded ref k R i test b (tr) := by
  by_cases hit : (b && (test (tr)).value) = true
  · simpa only [switched,Groups.omitted,hit,ite_true,excluded,true_and,pending] using
      (omitted_iff rich hh K e f k i x y w B limit room inj)
  have iff := Profile.entire_admitted hh k K e f x y w B limit room
  simp only [Groups.omitted,switched,excluded,hit,Bool.false_eq_true,ite_false,
    false_and,not_false_eq_true,true_and]
  exact and_congr_right fun _ ↦ not_congr iff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby.Deck
