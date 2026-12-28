module

public import Proofs.BeeKEM.Security.SelectLevelsExposureRank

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

def reports (t : Transcript (User m)) := (Scan.leaks t.log).toFinset

def revealed (q k : Nat) (t : Transcript (User m)) :=
  (reports t).biUnion fun p ↦ wallet q k t p.1 p.2

theorem mem_revealed :
    c ∈ revealed q k t ↔ ∃ x s, Query.compromise x s ∈ t.log ∧ c ∈ wallet q k t x s := by
  simp only [revealed,reports,mem_biUnion,Prod.exists,List.mem_toFinset,Scan.mem_leaks]

theorem revealed_iff : c ∈ revealed q k t ↔ Labeling.permitted k t c = false := by
  rw [mem_revealed,← Bool.not_eq_true]
  cases c with
  | inl b =>
    rw [Labeling.permitted_initial]
    push Not
    simp only [initial_mem]
    exact ⟨fun ⟨_,s,mem,rfl,low⟩ ↦ ⟨s,mem,low⟩,fun ⟨s,mem,low⟩ ↦ ⟨_,s,mem,rfl,low⟩⟩
  | inr j =>
    rw [Labeling.permitted_row]
    push Not
    simp only [row_mem]

theorem revealed_bound (run : Replay.RealLog q hh k t) :
    (revealed q k t).card ≤ (reports t).card * k :=
  card_biUnion_le_card_mul _ _ k fun _ _ ↦ wallet_bound run _ _

theorem row_positive {E : Evidence m q h} (hh : 0 < h) :
    0 < E.optimal.keep j ↔ E.row j = true := by
  constructor
  · exact (E.optimal_valid.2 j).1
  intro allowed
  have ok : E.Allows j E.optimal (0+1) :=
    ⟨fun _ ↦ allowed,fun l _ _ lt ↦ (Nat.not_succ_le_zero l (Nat.le_of_lt_succ lt)).elim⟩
  exact of_decide_eq_true ((Evidence.next_iff hh).mpr ok)

def fee (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (touched i t.log) ∩ revealed q k t

theorem fee_left : (fee k i t).toLeft = blocked k t := by
  ext b
  rw [fee,mem_toLeft,mem_inter,revealed_iff]
  have eq : Labeling.permitted (q := q) k t (.inl b) = false ↔ b ∈ blocked k t :=
    (LeafChoice.mem_blocked (h := 0) (q := q)).symm
  rw [eq,and_iff_right_of_imp]
  intro bad
  obtain ⟨_,leak⟩ := LeafChoice.mem_exposed.mp (LeafChoice.blocked_subset k t bad)
  exact Cover.of_leak leak

theorem fee_right (run : Replay.RealLog q hh k t) : (fee k i t).toRight = below h k i t 1 := by
  ext j
  rw [fee,mem_toRight,mem_inter,revealed_iff,Strata.mem_below run hh,mem_toRight,
    ← not_le,← Bool.not_eq_true]
  exact and_congr_right fun _ ↦ not_congr (row_positive (E := Evidence.byLog q h k t) (j := j) hh).symm

theorem fee_eq (run : Replay.RealLog q hh k t) : (fee k i t).card = debt h k i t 1 := by
  rw [← card_toLeft_add_card_toRight,fee_left,fee_right run,debt]

theorem debt_one (run : Replay.RealLog q hh k t) :
    debt h k i t 1 ≤ (reports t).card * k := by
  rw [← fee_eq run]
  exact (card_le_card inter_subset_right).trans (revealed_bound run)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure
