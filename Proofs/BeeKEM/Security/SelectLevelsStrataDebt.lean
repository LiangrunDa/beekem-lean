module

public import Proofs.BeeKEM.Security.SelectLevelsStrataExpiry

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

def below (h k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (touched i t.log).toRight.filter fun j ↦ expiryAt h j t d < ↑k

def debt (h k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  (blocked k t).card + (below h k i t d).card

variable (run : Replay.RealLog q hh k t)

include run

theorem mem_below (cap : d ≤ h) :
    j ∈ below h k i t d ↔ j ∈ (touched i t.log).toRight ∧
      (Evidence.byLog q h k t).optimal.keep j < d := by
  rw [below,mem_filter,short_iff run cap]

theorem split_rows (cap : d ≤ h) :
    rows hh k i t d = below h k i t d ∪ above hh i t d := by
  ext j
  rw [rows,outside_iff,mem_union,mem_below run cap,above,Lineage.higher,mem_filter,
    ← and_or_left,or_comm]

variable (top : (Evidence.byLog q h k t).optimal.keep i = h)
include top

theorem separate_rows (cap : d ≤ h) :
    Disjoint (below h k i t d) (above hh i t d) := by
  refine disjoint_left.mpr fun j short high ↦ ?_
  have le := (Retention.upper (Retention.mandatory hh top)).2 j
  exact ((mem_below run cap |>.mp short).2.trans (mem_filter.mp high).2).not_ge le

theorem total_cost (cap : d ≤ h) :
    (blocked k t).card + (rows hh k i t d).card =
      debt h k i t d + (above hh i t d).card := by
  rw [split_rows run cap,card_union_of_disjoint (separate_rows run top cap),debt,add_assoc]

theorem fits_cut (up : IsUpdate t.log (i.val+1)) (r : Nat)
    (paid : debt h k i t (cut h r i t) + 2^r ≤ R+1) : Fits hh k R i t := by
  have low := cut_lt hh r i t
  have cap := cut_bound run up r
  refine fits_of_height hh top ⟨_,low.trans_le (Nat.le_succ _)⟩ ?_
  change (blocked k t).card + (rows hh k i t (cut h r i t)).card ≤ R
  rw [total_cost run top low.le]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
