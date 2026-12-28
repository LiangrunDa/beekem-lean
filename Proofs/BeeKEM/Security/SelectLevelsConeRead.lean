module

public import Proofs.BeeKEM.Security.SelectLevelsConeRecords

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

namespace Stamp

variable (s : Stamp m)

theorem founder (pos : 0 < c) :
    HeaderLog.founder (trace s c).dag (trace s c).log =
      (Roster.creator (trace s c).dag (trace s c).log c).getD 0 := by
  unfold HeaderLog.founder
  rw [events]
  simp [pos]

theorem update (le : j ≤ c) : IsUpdate (trace s c).log j ↔
    ∃ b, Roster.eventAt (trace s c).log j = some (.update b) := by
  rw [event s le]
  constructor
  · rintro ⟨b,found⟩
    obtain ⟨u,_,eq⟩ := List.mem_map.mp found
    have both := item s u
    rw [eq,Roster.item] at both
    obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj both)
    exact ⟨b,congrArg some h.symm⟩
  rintro ⟨b,hb⟩
  refine ⟨b,List.mem_map.mpr ⟨j,List.mem_cons_of_mem _
    (List.mem_range.mpr (Nat.lt_succ_of_le le)),?_⟩⟩
  unfold query
  rw [Option.some.inj hb]

end Stamp

open Stamp (trace)

theorem read (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : a.val+1 ∈ t.dag.atEvent (i.val+1)) :
    (Evidence.byLog q h 0 (trace (stamp (i.val+1) t) (i.val+1))).inputs a =
      (Evidence.byLog q h 0 t).inputs a := by
  have same := (stamp_trace run up).symm
  have found := creator_eq same
  rw [founder run up] at found
  have base := Stamp.founder (stamp (i.val+1) t) (Nat.succ_pos i.val)
  rw [← found,Option.getD_some] at base
  have idx : Evidence.issued t a =
      Evidence.issued (trace (stamp (i.val+1) t) (i.val+1)) a := by
    apply Bool.eq_iff_iff.mpr
    rw [Evidence.issued_iff,Evidence.issued_iff,is_update run up mem,
      Stamp.update _ (le_event mem),(record same mem).2]
  have rows := replay_eq (HeaderLog.label (Evidence.separate m q h)) same base.symm (q+1) _ mem
  simp only [Evidence.byLog,Evidence.observe,Evidence.view,HeaderLog.peerRows,idx,rows]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
