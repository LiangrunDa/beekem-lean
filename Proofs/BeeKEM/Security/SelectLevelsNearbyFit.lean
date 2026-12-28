module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

namespace Deck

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

theorem found_iff (hit : Screen.Accept k i.val (tr)) :
    (C.lookup hh k R i (tr)).value.isSome = true ↔ Near ref k R i (tr) := by
  have ok := Directory.anchor_actual hh K e f k x y w B limit room
  rw [C.some_iff hh k R i (tr) ok]
  constructor
  · rintro ⟨a,small,adm⟩
    obtain ⟨b,base⟩ := rich.listed a
    rw [base] at small
    refine ⟨b,C.profile i a,?_,Mixed.deep _ _,Mixed.cap _ _,small⟩
    rw [Evidence.byLog_eq inj]
    rw [Mixed.same_eq inj] at adm
    exact (Profile.admitted_iff_valid hh _ k K e f x y w B limit room (.of_injective inj)).mp adm
  rintro ⟨b,M,valid,deep,cap,small⟩
  have len : (tr).log.length ≤ q+1 := limit.length ((D).derived f).game k w (x,y)
  obtain ⟨a,base,agree⟩ := rich.get i (tr) M b cap (Biased.touched_le hit len) small
  refine ⟨a,?_,Mixed.copy_ok hh K e f k i x y w B limit room inj deep agree valid⟩
  rwa [profile,base,edits_eq agree]

theorem omitted_iff :
    (C.groups hh k R i).omitted hh k i x (tr) ↔ pending ref k R i (tr) := by
  have small := Directory.anchor_actual hh K e f k x y w B limit room
  have found := found_iff rich hh K e f k i x y w B limit room inj
  simp only [Groups.omitted,groups,pending]
  cases eq : (C.lookup hh k R i (tr)).value with
  | none =>
    have no (hit : Screen.Accept k i.val (tr)) : ¬ Near ref k R i (tr) := by
      rw [← found hit,eq]
      simp
    have iff := Profile.entire_admitted hh k K e f x y w B limit room
    exact ⟨fun h ↦ ⟨h.1,no h.1,mt iff.mpr h.2⟩,fun h ↦ ⟨h.1,mt iff.mp h.2.2⟩⟩
  | some j =>
    have yes := (C.sound hh k R i (tr) small eq).2
    rw [Mixed.same_eq inj] at yes
    exact ⟨fun h ↦ (h.2 yes).elim,fun h ↦ (h.2.1 ((found h.1).mp (by simp [eq]))).elim⟩

end Deck

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
