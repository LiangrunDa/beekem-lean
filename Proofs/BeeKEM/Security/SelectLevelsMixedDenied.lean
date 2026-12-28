module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsMixedSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

open Cover (touched)

def models (m q h : Nat) (_ : Fin 1) := Evidence.separate m q h

def Denied (q h k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Evidence.byLog q h k t).optimal.keep i < h

def Over (q h k b : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Evidence.byLog q h k t).optimal.keep i = h ∧
    b < price h (touched i t.log)

variable {b : Nat}

noncomputable def menu (m : Nat) (hh : 0 < h) (pos : 0 < b) (i : Slot q) :=
  (pool m h i).directory hh pos (models m q h)

theorem ready (m : Nat) (hh : 0 < h) (pos : 0 < b) (i : Slot q) :
    (menu m hh pos i).Deep i := (pool m h i).ready hh pos _

theorem price_pos (h : Nat) (s : Finset (Coord m q)) : 0 < price h s := by
  unfold price
  positivity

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

variable (pos : 0 < b)

theorem found_deep (yes : (menu m hh pos i).found hh k (tr)) :
    (E).optimal.keep i = h := by
  obtain ⟨j,adm⟩ := yes
  let N := (menu m hh pos i).profile j
  have valid : (E).Valid N := by
    rw [Evidence.byLog_eq inj]
    apply (Profile.admitted_iff_valid hh N k K e f x y w B limit room (.of_injective inj)).mp
    rw [← same_eq inj]
    exact adm 0
  have le := valid.le_optimal i
  rw [min_eq_right (show h ≤ N.keep i from ready m hh pos i j)] at le
  exact le_antisymm ((E).optimal_le _) le

theorem blocked (no : Denied q h k i (tr)) : Wallet.Blocked k i (tr) := by
  apply Wallet.blocked_iff.mpr
  intro free
  let N := rosterLeast (tr).dag (tr).log i
  have yes := Profile.rowsOf_admitted hh k K e f x y w B limit room N
    (rosterLeast_rostered _ _ _) free
  have valid : (E).Valid (Profile.rowsOf h N) := by
    rw [Evidence.byLog_eq inj]
    exact (Profile.admitted_iff_valid hh _ k K e f x y w B limit room (.of_injective inj)).mp yes
  have le := valid.le_optimal i
  have eq : N.row i = true := rosterLeast_active ..
  exact no.2.not_ge (by simpa only [Profile.rowsOf,eq,↓reduceIte,min_self] using le)

theorem dense (deep : (E).optimal.keep i = h)
    (cheap : price h (touched i (tr).log) ≤ b) :
    (pool m h i).Dense hh (models m q h) k (tr) b := by
  let s := touched i (tr).log
  refine (lower s (E).optimal (E).optimal_le).trans (Nat.mul_le_mul cheap (card_le_card ?_))
  intro r mem
  apply (successful_iff _ _ _ _ _ _).mpr
  exact fun _ ↦ copy_ok hh K e f k i x y w B limit room inj deep
    ((matching_iff r s (E).optimal).mp mem) (E).optimal_valid

theorem found (deep : (E).optimal.keep i = h)
    (cheap : price h (touched i (tr).log) ≤ b) :
    (menu m hh pos i).found hh k (tr) :=
  (pool m h i).found_of_dense hh pos (models m q h) k (tr)
    (dense hh K e f k i x y w B limit room inj deep cheap)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
