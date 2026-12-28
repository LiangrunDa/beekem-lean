module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyMinimum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

open Wallet (necessary)
open Lineage (plan Review)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

local notation "M₀" => plan q hh V (i.val+1)
local notation "review" => Review V (i.val+1) (Transcript.log Y) k

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

variable (R : Nat)

theorem origin_iff (hit : Screen.Accept k i.val (tr)) :
    Near (origin m q h) k R i (tr) ↔ review ∧ (active i (M₀)).card ≤ R := by
  constructor
  · intro yes
    refine ⟨(full_iff_review hh K e f k i x y w B limit room inj hit).mp yes.full,?_⟩
    obtain ⟨b,M,v,deep,_,le⟩ := yes
    exact (card_le_card (minimum hh K e f k i x y w B limit room inj hit.2.2 v deep)).trans le
  rintro ⟨valid,le⟩
  refine ⟨0,M₀,?_,?_,Lineage.cap,?_⟩
  · rw [Evidence.byLog_eq inj]
    exact (Lineage.plan_iff_review hh K e f k x y w B i limit room hit).mpr valid
  · have top := Lineage.top q hh (V) (i.val+1)
    rwa [slot_number] at top
  rw [origin,changes hh K e f k i x y w B limit room inj hit.2.2]
  exact le

theorem denied_pending (bad : Mixed.Denied q h k i (tr)) :
    pending (origin m q h) k R i (tr) := by
  refine ⟨bad.1,fun yes ↦ bad.2.ne yes.full,?_⟩
  have no := Mixed.blocked hh K e f k i x y w B limit room inj bad
  exact fun free ↦ Wallet.blocked_iff.mp no (free.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

theorem pending_iff :
    pending (origin m q h) k R i (tr) ↔ Mixed.Denied q h k i (tr) ∨
      (Screen.Accept k i.val (tr) ∧ review ∧ R < (active i (M₀)).card ∧
        ¬ (Profile.entire m q).OutsideWallet (tr).log k) := by
  constructor
  · rintro ⟨hit,no,blocked⟩
    rcases ((E).optimal_le i).lt_or_eq with lt|eq
    · exact .inl ⟨hit,lt⟩
    have ok := (full_iff_review hh K e f k i x y w B limit room inj hit).mp eq
    refine .inr ⟨hit,ok,lt_of_not_ge fun le ↦ no ?_,blocked⟩
    exact (origin_iff hh K e f k i x y w B limit room inj R hit).mpr ⟨ok,le⟩
  rintro (bad|⟨hit,_,many,blocked⟩)
  · exact denied_pending hh K e f k i x y w B limit room inj R bad
  exact ⟨hit,fun ok ↦ many.not_ge
    ((origin_iff hh K e f k i x y w B limit room inj R hit).mp ok).2,blocked⟩

theorem active_le (up : IsUpdate (tr).log (i.val+1)) :
    (active i (M₀)).card ≤ min (((tr).dag.past (i.val+1)).card+1) (i.val+1) := by
  have log : Roster.Aligned V (tr).dag (tr).log := Roster.aligned_derived (D) k (x,y) w B f
  exact (card_le_card (inside_roster hh K e f k i x y w B limit room inj up)).trans
    (history_bound log i)

theorem pending_short (few : Screen.Accept k i.val (tr) →
    min (((tr).dag.past (i.val+1)).card+1) (i.val+1) ≤ R) :
    pending (origin m q h) k R i (tr) ↔ Mixed.Denied q h k i (tr) := by
  rw [pending_iff hh K e f k i x y w B limit room inj R]
  exact or_iff_left fun rest ↦ rest.2.2.1.not_ge
    ((active_le hh K e f k i x y w B limit room inj rest.1.2.2).trans (few rest.1))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
