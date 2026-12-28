module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive.Ordinal (issued_le)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}

open Timing (counter)
open Turns (segment positive_segment)
open Online.Adaptive.Ordinal (same_slot)

variable {s : View} {e : Nat}

theorem slot_eq (run : Replay.RealLog q hh k t) (pos : 0 < e)
    (rot : Query.update b e ∈ t.log) : (Repeated.slot q e).val+1 = e := by
  cases run with
  | mk K f g x y w A limit room inj =>
    have log := Roster.aligned_derived (generate m q h hh K f) k (x,y) w A g
    have alloc := allocated_derived hh K f g k x y w A limit room
    exact alloc.bound.number (update_of_log log pos rot).1

theorem prefix_ranks (run : Replay.RealLog q hh k t)
    (leak : Query.compromise b s ∈ t.log) :
    (rotations t.log s b).image (fun e ↦ atSlot t (Repeated.slot q e) b) =
      Ioc 0 (counter t.log s b) := by
  have valid (e) (he : e ∈ rotations t.log s b) :
      (Repeated.slot q e).val+1 = e ∧
        Query.update b ((Repeated.slot q e).val+1) ∈ t.log := by
    obtain ⟨seen,rot⟩ := mem_rotations.mp he
    have eq := slot_eq run (run.log.toActual.positive _ _ leak e seen) rot
    exact ⟨eq,by rwa [eq]⟩
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨eq,rot⟩ := valid e he
    exact mem_Ioc.mpr ⟨Turns.pos_at rot,(Turns.seen_iff run.log leak rot).mp
      (by rw [eq]; exact (mem_rotations.mp he).1)⟩
  rw [Nat.card_Ioc,Nat.sub_zero,Timing.counter_eq,card_image_of_injOn]
  intro u hu v hv eq
  obtain ⟨left,one⟩ := valid u hu
  obtain ⟨right,two⟩ := valid v hv
  exact left.symm.trans ((congrArg (fun j : Slot q ↦ j.val+1) (same_slot run one two eq)).trans right)

theorem real_ban (run : Replay.RealLog q hh k t) (bad : r ∈ bans k t b) :
    r ∈ present q t b := by
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · exact mem_demand.mpr (.inl ⟨rfl,rfl⟩)
  obtain ⟨s,leak,mem⟩ := mem_bans.mp bad
  have le := (mem_Ioc.mp ((positive_segment pos).mp mem)).2
  have rank : r ∈ Ioc 0 (counter t.log s b) := mem_Ioc.mpr ⟨pos,le⟩
  rw [← prefix_ranks run leak] at rank
  obtain ⟨e,he,rfl⟩ := mem_image.mp rank
  obtain ⟨seen,rot⟩ := mem_rotations.mp he
  have eq := slot_eq run (run.log.toActual.positive _ _ leak _ seen) rot
  exact mem_demand.mpr (.inr ⟨Repeated.slot q e,rfl,by rwa [eq],rfl⟩)

theorem forbidden_eq (run : Replay.RealLog q hh k t) : forbidden q k t = bans k t := by
  funext b
  exact inter_eq_left.mpr fun _ mem ↦ real_ban run mem

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
