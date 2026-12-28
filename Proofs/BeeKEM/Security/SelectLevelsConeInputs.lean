module

public import Proofs.BeeKEM.Security.SelectLevelsConeStamp

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

theorem aligned (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P), Roster.Aligned v t.dag t.log ∧
      i.val+1 ∈ v.seen := by
  cases run with
  | mk K e f x y w B _ _ _ =>
    have log := Roster.aligned_derived (generate m q h hh K e) k (x,y) w B f
    obtain ⟨_,sent⟩ := up
    exact ⟨_,_,log,(update_of_log log (Nat.succ_pos _) sent).1⟩

theorem founder (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    Roster.creator t.dag t.log (i.val+1) = some (HeaderLog.founder t.dag t.log) := by
  obtain ⟨_,_,log,issued⟩ := aligned run up
  rw [log.creator issued,HeaderLog.founder_eq log ⟨_,issued⟩]

theorem is_update (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : j ∈ t.dag.atEvent (i.val+1)) :
    IsUpdate t.log j ↔ ∃ b, Roster.eventAt t.log j = some (.update b) := by
  obtain ⟨_,v,log,issued⟩ := aligned run up
  rw [← log.graph] at mem
  have seen := v.net.dag.event_subset v.closed issued mem
  apply exists_congr
  intro b
  rw [log.event seen,Option.some.injEq,← Roster.update_log,
    log.records j (log.positive j seen),and_iff_right seen]

theorem inputs_eq (first : Replay.RealLog q hh k t) (second : Replay.RealLog q hh k' r)
    (one : IsUpdate t.log (i.val+1)) (two : IsUpdate r.log (i.val+1))
    (same : stamp (i.val+1) t = stamp (i.val+1) r)
    (mem : a.val+1 ∈ t.dag.atEvent (i.val+1)) :
    (Evidence.byLog q h k t).inputs a = (Evidence.byLog q h k' r).inputs a := by
  have found := creator_eq same
  rw [founder first one,founder second two,Option.some.injEq] at found
  have idx : Evidence.issued t a = Evidence.issued r a := by
    apply Bool.eq_iff_iff.mpr
    rw [Evidence.issued_iff,Evidence.issued_iff,is_update first one mem,
      is_update second two (view_eq same ▸ mem),(record same mem).2]
  have rows := replay_eq (HeaderLog.label (Evidence.separate m q h)) same found (q+1) _ mem
  simp only [Evidence.byLog,Evidence.observe,Evidence.view,HeaderLog.peerRows,idx,rows]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
