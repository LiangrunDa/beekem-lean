module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsNecessary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

open Turns (atSlot)

theorem initial_eq (q h k : Nat) (t : Transcript (User m)) :
    avoid (Evidence.byLog q h k t) = blocked k t :=
  Finset.ext fun _ ↦ mem_avoid.trans LeafChoice.mem_blocked.symm

theorem row_denied (log : Timing.EntryLog t.dag t.log) :
    (Evidence.byLog q h k t).row j = false ↔
    ∃ b, Query.update b (j.val+1) ∈ t.log ∧ (b,atSlot t j b) ∈ Turns.table k t := by
  change Common.Pack.Labeling.permitted k t (.inr j) = false ↔ _
  rw [← Bool.not_eq_true,Common.Pack.Labeling.permitted_row]
  push Not
  constructor
  · rintro ⟨b,s,leak,seen,rot,lt⟩
    exact ⟨b,rot,Turns.mem_table.mpr (Turns.mem_bans.mpr ⟨_,leak,
      (Turns.at_segment log leak rot).mpr ⟨seen,lt⟩⟩)⟩
  rintro ⟨b,rot,bad⟩
  obtain ⟨s,leak,miss⟩ := Turns.mem_bans.mp (Turns.mem_table.mp bad)
  obtain ⟨seen,lt⟩ := (Turns.at_segment log leak rot).mp miss
  exact ⟨b,s,leak,seen,rot,lt⟩

theorem refused_bound (log : Timing.EntryLog t.dag t.log) :
    (refused T (Evidence.byLog q h k t)).card ≤ ((Turns.table k t).filter (0 < ·.2)).card := by
  let S := refused T (Evidence.byLog q h k t)
  have loc (j : ↥S) : ∃ b, Query.update b (j.val.val+1) ∈ t.log ∧
      (b,atSlot t j.val b) ∈ Turns.table k t := (row_denied log).mp (mem_filter.mp j.property).2
  choose b rot live using loc
  change S.card ≤ _
  rw [← card_attach]
  refine card_le_card_of_injOn (fun j : ↥S ↦ (b j,atSlot t j.val (b j))) ?_ ?_
  · exact fun j _ ↦ mem_filter.mpr ⟨live j,Turns.pos_at (rot j)⟩
  intro u _ v _ eq
  obtain ⟨same,num⟩ := Prod.mk.inj eq
  have old := rot u
  rw [same] at old num
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt fun lt ↦ num.not_gt ((Turns.rank_lt log (rot v) old).mpr lt))
    (le_of_not_gt fun lt ↦ num.not_lt ((Turns.rank_lt log old (rot v)).mpr lt))

theorem joint_bans (log : Timing.EntryLog t.dag t.log) :
    (avoid (Evidence.byLog q h k t)).card + (refused T (Evidence.byLog q h k t)).card ≤
      (Turns.table k t).card := by
  rw [initial_eq,← card_filter_add_card_filter_not (s := Turns.table k t) (p := fun z ↦ 0 < z.2),
    add_comm]
  refine Nat.add_le_add (refused_bound log) ?_
  exact card_le_card_of_injOn (fun b ↦ (b,0))
    (fun _ mem ↦ mem_filter.mpr ⟨Turns.mem_table.mpr (Turns.zero_bans.mpr mem),lt_irrefl _⟩)
    (fun _ _ _ _ eq ↦ (Prod.mk.inj eq).1)

def excess (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (high (rows i t) (required hh i t)).card

theorem count_le (run : Replay.RealLog q hh k t) :
    smaller (Evidence.byLog q h k t) (rows i t) (required hh i t) ≤
      (Scan.leaks t.log).toFinset.card * k + excess hh i t := by
  exact Nat.add_le_add_right ((Nat.add_le_add (min_le_right ..) (min_le_right ..)).trans
    ((joint_bans run.log).trans (Turns.table_bound run))) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
