module

public import Proofs.BeeKEM.Security.SelectLevelsExpansionControl

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

def AtDistance {W : Nat} (ref : Fin W → Seed m q h) (k r : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    Near ref k r i t ∧ ∀ u < r, ¬ Near ref k u i t

theorem distance_unique {W k r s : Nat} {ref : Fin W → Seed m q h}
    {i : Slot q} {t : Transcript (User m)} (a : AtDistance ref k r i t) (b : AtDistance ref k s i t) :
    r = s := by
  rcases lt_trichotomy r s with lt|eq|gt
  · exact (b.2.2.2 r lt a.2.2.1).elim
  · exact eq
  exact (a.2.2.2 s gt b.2.2.1).elim

theorem distance_zero {W k : Nat} {ref : Fin W → Seed m q h}
    {i : Slot q} {t : Transcript (User m)} :
    AtDistance ref k 0 i t ↔ Screen.Accept k i.val t ∧
      ¬ (Profile.entire m q).OutsideWallet t.log k ∧ Near ref k 0 i t := by
  simp [AtDistance]

theorem distance_succ {W k r : Nat} {ref : Fin W → Seed m q h}
    {i : Slot q} {t : Transcript (User m)} :
    AtDistance ref k (r+1) i t ↔ Screen.Accept k i.val t ∧
      ¬ (Profile.entire m q).OutsideWallet t.log k ∧ (¬ Near ref k r i t) ∧ Near ref k (r+1) i t := by
  constructor
  · rintro ⟨hit,no,yes,least⟩
    exact ⟨hit,no,least r (Nat.lt_succ_self _),yes⟩
  rintro ⟨hit,no,prior,yes⟩
  exact ⟨hit,no,yes,fun _ lt old ↦ prior (old.mono (Nat.le_of_lt_succ lt))⟩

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

theorem at_origin (r : Nat) :
    AtDistance (origin m q h) k r i (tr) ↔ Screen.Accept k i.val (tr) ∧
      ¬ (Profile.entire m q).OutsideWallet (tr).log k ∧ review ∧ (active i (M₀)).card = r := by
  have eq := origin_iff hh K e f k i x y w B limit room inj
  constructor
  · rintro ⟨hit,no,yes,least⟩
    obtain ⟨passed,le⟩ := (eq r hit).mp yes
    exact ⟨hit,no,passed,le_antisymm le (le_of_not_gt fun lt ↦
      least _ lt ((eq _ hit).mpr ⟨passed,le_rfl⟩))⟩
  rintro ⟨hit,no,passed,rfl⟩
  exact ⟨hit,no,(eq _ hit).mpr ⟨passed,le_rfl⟩,fun u lt old ↦ lt.not_ge ((eq u hit).mp old).2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
