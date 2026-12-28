module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentActual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}
variable {F : CoveringArray.Table (Coord m q) W} {l : Fin h}

def pairAt (F : CoveringArray.Table (Coord m q) W) (l : Fin h) :=
  both F (lower m q l) (upper m q l)

def stack (h : Nat) (F : CoveringArray.Table (Coord m q) W)
    (a : Fin (h * (W+W))) : Seed m q h :=
  let p : Fin h × Fin (W+W) := finProdFinEquiv.symm a
  pairAt F p.1 p.2

def catalog (hh : 0 < h) (F : CoveringArray.Table (Coord m q) W) :=
  Strata.join (Strata.catalog m q hh) (stack h F)

theorem stack_iff :
    Near (stack h F) k R i t ↔ ∃ l : Fin h, Near (pairAt F l) k R i t := by
  constructor
  · rintro ⟨a,ok⟩
    let p : Fin h × Fin (W+W) := finProdFinEquiv.symm a
    exact ⟨p.1,p.2,ok⟩
  rintro ⟨l,a,ok⟩
  refine ⟨finProdFinEquiv (l,a),?_⟩
  rw [stack,Equiv.symm_apply_apply]
  exact ok

def Enough (hh : 0 < h) (k R b r : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Strata.Fits hh k R i t ∨ ∃ d < h, price hh k b r i t d ≤ R

def Possible (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Strata.Fits hh k R i t ∨ ∃ d < h, fixed hh k i t d ≤ R

variable (run : Replay.RealLog q hh k t)
include run

theorem paid (cover : Biased.Covers b r F) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (cost : price hh k b r i t l.val ≤ R) : Near (pairAt F l) k R i t := by
  refine both_of_charge run (compatible m q l) cover top ?_
  rwa [price_eq hh top l]

theorem spent (hit : Near (pairAt F l) k R i t) : fixed hh k i t l.val ≤ R := by
  rw [← common_cost hh hit.full l]
  exact both_le run (compatible m q l) hit

theorem pay (cover : Biased.Covers b r F) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (fit : Enough hh k R b r i t) : Near (catalog hh F) k R i t := by
  rw [catalog,Strata.join_iff,Strata.catalog_iff run,stack_iff]
  rcases fit with flat|⟨d,lt,cost⟩
  · exact .inl ⟨top,flat⟩
  exact .inr ⟨⟨d,lt⟩,paid run cover top cost⟩

theorem possible (hit : Near (catalog hh F) k R i t) : Possible hh k R i t := by
  rw [catalog,Strata.join_iff,Strata.catalog_iff run,stack_iff] at hit
  rcases hit with flat|⟨l,yes⟩
  · exact .inl flat.2
  exact .inr ⟨l.val,l.isLt,spent run yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
