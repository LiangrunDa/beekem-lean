module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsDemand

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

def table (k : Nat) (t : Transcript (User m)) :=
  (Scan.leaks t.log).toFinset.biUnion fun z ↦
    (segment k t z.2 z.1).image fun r ↦ (z.1,r)

theorem mem_table : (b,r) ∈ table k t ↔ r ∈ bans k t b := by
  simp only [table,mem_biUnion,List.mem_toFinset,Prod.exists,Scan.mem_leaks,
    mem_image,Prod.mk.injEq,mem_bans]
  constructor
  · rintro ⟨u,s,leak,y,mem,rfl,rfl⟩
    exact ⟨s,leak,mem⟩
  rintro ⟨s,leak,mem⟩
  exact ⟨_,s,leak,_,mem,rfl,rfl⟩

theorem table_bound (run : Replay.RealLog q hh k t) :
    (table k t).card ≤ (Scan.leaks t.log).toFinset.card * k := by
  let pairs := (Scan.leaks t.log).toFinset
  have le (z : User m × View) (mem : z ∈ pairs) :
      ((segment k t z.2 z.1).image fun r ↦ (z.1,r)).card ≤ k :=
    card_image_le.trans (card_segment run (Scan.mem_leaks.mp (List.mem_toFinset.mp mem)))
  exact card_biUnion_le.trans (by simpa using sum_le_sum le)

theorem total_bound (run : Replay.RealLog q hh k t) :
    (table k t).card ≤ t.log.length * k := by
  refine (table_bound run).trans (Nat.mul_le_mul_right _ ?_)
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem zero_want : 0 ∈ want hh i t b ↔ b ∈ Names.mandatory hh i t := by
  rw [mem_want,Names.mem_mandatory]
  constructor
  · rintro (⟨on,_⟩|⟨j,need,hz⟩)
    · exact on
    exact ((pos_at need.2).ne hz).elim
  exact fun on ↦ .inl ⟨on,rfl⟩

theorem zero_bans : 0 ∈ bans k t b ↔ b ∈ LeafChoice.blocked k t := by
  rw [mem_bans,LeafChoice.blocked,mem_filter,and_iff_right (mem_univ _),
    ← Bool.not_eq_true,Common.Pack.Labeling.permitted_initial]
  push Not
  simp only [zero_segment,initial_iff]

theorem no_initial (clean : ∀ b, Disjoint (want hh i t b) (bans k t b)) :
    Disjoint (Names.mandatory hh i t) (LeafChoice.blocked k t) :=
  disjoint_left.mpr fun b mem bad ↦ disjoint_left.mp (clean b)
    (zero_want.mpr mem) (zero_bans.mpr bad)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
