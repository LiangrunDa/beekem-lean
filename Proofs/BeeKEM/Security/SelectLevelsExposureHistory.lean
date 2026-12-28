module

public import Proofs.BeeKEM.Security.SelectLevelsExposureFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Common.Pack (Labeling)
open Cover (touched)
open TracePlan (required)
open Strata (above below debt)
open LeafChoice (blocked)
open Scan (personalEvents issuedAfter lastAdd)

variable {t : Transcript (User m)} {i j : Slot q} {x b : User m} {s : View}
    {k R a l : Nat} {hh : 0 < h} {c u : Coord m q}

def history (q : Nat) (t : Transcript (User m)) :=
  univ.filter fun c : Coord m q ↦ ∃ p ∈ reports t, LiveAt t p.1 p.2 c

theorem mem_history : c ∈ history q t ↔
    ∃ x s, Query.compromise x s ∈ t.log ∧ LiveAt t x s c := by
  rw [history,mem_filter,and_iff_right (mem_univ _)]
  simp only [reports,Prod.exists,List.mem_toFinset,Scan.mem_leaks]

theorem history_left (q : Nat) (t : Transcript (User m)) :
    (history q t).toLeft = LeafChoice.exposed t := by
  ext b
  rw [mem_toLeft,mem_history,LeafChoice.mem_exposed]
  exact ⟨fun ⟨_,s,mem,eq⟩ ↦ ⟨s,eq ▸ mem⟩,fun ⟨s,mem⟩ ↦ ⟨_,s,mem,rfl⟩⟩

theorem history_right :
    j ∈ (history q t).toRight ↔
      ∃ x s, Query.compromise x s ∈ t.log ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ t.log := by
  rw [mem_toRight,mem_history]
  rfl

theorem revealed_sub (q k : Nat) (t : Transcript (User m)) : revealed q k t ⊆ history q t := by
  intro c mem
  obtain ⟨x,s,leak,active⟩ := mem_revealed.mp mem
  exact mem_history.mpr ⟨x,s,leak,(mem_wallet.mp active).1⟩

def limit (q k : Nat) (t : Transcript (User m)) :=
  min ((reports t).card * k) (history q t).card

theorem fee_le (run : Replay.RealLog q hh k t) :
    (fee k i t).card ≤ limit q k t :=
  (card_le_card inter_subset_right).trans
    (le_min (revealed_bound run) (card_le_card (revealed_sub q k t)))

variable (run : Replay.RealLog q hh k t) (top : (Evidence.byLog q h k t).optimal.keep i = h)
include run top

theorem cost_one :
    (blocked k t).card + (Strata.rows hh k i t 1).card =
      (fee k i t).card + (above hh i t 1).card := by
  rw [Strata.total_cost run top hh,fee_eq run]

theorem fits (paid : limit q k t + (above hh i t 1).card ≤ R) :
    Strata.Fits hh k R i t := by
  refine Strata.fits_of_height hh top ⟨1,Nat.lt_succ_of_le hh⟩ ?_
  change (blocked k t).card + (Strata.rows hh k i t 1).card ≤ R
  rw [cost_one run top]
  exact (Nat.add_le_add_right (fee_le run) _).trans paid

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure
