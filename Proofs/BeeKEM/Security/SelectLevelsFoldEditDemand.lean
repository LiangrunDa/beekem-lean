module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same Chart same_slot)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {M : Mask m q} {C : Script m q R}

theorem zero_iff : 0 ∈ demand M t b ↔ M.initial b = true := by
  constructor
  · intro yes
    rcases mem_demand.mp yes with ⟨on,_⟩|⟨j,_,rot,eq⟩
    · exact on
    exact ((Turns.pos_at rot).ne eq).elim
  exact fun on ↦ mem_demand.mpr (.inl ⟨on,rfl⟩)

theorem row_iff (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    atSlot t j b ∈ demand M t b ↔ M.row j = true := by
  constructor
  · intro yes
    rcases mem_demand.mp yes with ⟨_,eq⟩|⟨l,on,up,eq⟩
    · exact ((Turns.pos_at rot).ne' eq).elim
    exact (same_slot run rot up eq).symm ▸ on
  exact fun on ↦ mem_demand.mpr (.inr ⟨j,on,rot,rfl⟩)

theorem contains_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Neighborhood.Sub (required hh i t).leaves M ↔ ∀ b, want hh i t b ⊆ demand M t b := by
  constructor
  · intro sub b r hr
    rcases mem_demand.mp hr with ⟨on,rfl⟩|⟨j,on,rot,rfl⟩
    · exact zero_iff.mpr (sub.1 b on)
    exact (row_iff run rot).mpr (sub.2 j on)
  intro ok
  refine ⟨fun b on ↦ zero_iff.mp (ok b (zero_iff.mpr on)),?_⟩
  intro j on
  obtain ⟨b,rot⟩ := SharedRows.issued run hit.2.2 (j := j) (of_decide_eq_true on)
  exact (row_iff run rot).mp (ok b ((row_iff run rot).mpr on))

theorem fits_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers M hh k i t ↔ ∀ b, fits (demand M t b) (want hh i t b) (bans k t b) := by
  rw [Covers,Turns.outside_iff run.log,contains_iff run hit,and_comm]
  exact forall_and.symm

theorem errors_empty (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    errors (demand M t) (want hh i t) (bans k t) = ∅ ↔ Covers M hh k i t := by
  rw [fits_iff run hit]
  simp only [eq_empty_iff_forall_notMem,mem_errors,not_not]

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
