module

public import Proofs.BeeKEM.Security.SelectLevelsStrataHigher

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)
open LeafChoice (blocked)

variable {t : Transcript (User m)} {i j u : Slot q} {x : User m}
    {k R W d : Nat} {hh : 0 < h} {M N : Profile m q}

open Replay.Ranked (adds adds_eq)
open Lineage (higher)
open Origin

def targetBound (h : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min (h-1) (Nat.clog 2 (adds t (i.val+1)+2))

def above (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  higher (touched i t.log).toRight (required hh i t) d

theorem above_le (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) (d : Nat) :
    (above hh i t d).card + 1 ≤ 2^(targetBound h i t - d) := by
  cases run with
  | mk K e f x y w B budget room inj =>
    let D := generate m q h hh K e
    let v := Data.derivedFinal D f B k w (x,y)
    let tr := Public.visible (Game.run (Source.game (Data.derived D f)) B k w (x,y))
    obtain ⟨mem,u,τ,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B budget room
    have log : Roster.Aligned v tr.dag tr.log := Roster.aligned_derived D k (x,y) w B f
    have off : Repeated.slot q (i.val+1) ∉ (touched i tr.log).toRight := by
      rw [slot_number]
      exact fun seen ↦ (lt_irrefl i) (Replay.Nearby.before (t := tr) (mem_toRight.mp seen))
    have cap : (v.net.materialize (v.net.dag.past (i.val+1))).depth ≤ targetBound h i tr := by
      rw [targetBound,adds_eq log mem]
      exact le_min (Nat.le_sub_one_of_lt (alloc.row _ mem _ _ sent).1) (depth_materialize ..)
    rw [above,TracePlan.required_eq hh K e f k i x y w B budget room inj up]
    exact (Lineage.higher_capacity alloc inj mem sent off d).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cap d))

def cut (h : Nat) (r : Nat) (i : Slot q) (t : Transcript (User m)) :=
  targetBound h i t - r

theorem cut_lt (hh : 0 < h) (r : Nat) (i : Slot q) (t : Transcript (User m)) :
    cut h r i t < h :=
  (Nat.sub_le _ _).trans_lt ((min_le_left _ _).trans_lt (Nat.sub_lt hh Nat.one_pos))

theorem cut_bound (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) (r : Nat) :
    (above hh i t (cut h r i t)).card + 1 ≤ 2^r := by
  refine (above_le run up _).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold cut
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
