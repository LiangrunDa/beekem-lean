module

public import Proofs.BeeKEM.Security.SelectLevelsConeGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open Stamp

theorem le_event (mem : j ∈ t.dag.atEvent c) : j ≤ c := by
  rcases mem_insert.mp mem with rfl|old
  · exact le_rfl
  exact (t.dag.ranked old).le

theorem graph_at (mem : j ∈ t.dag.atEvent c) :
    (graph (stamp c t)).past j = t.dag.past j := by
  have raw {u : Nat} (hu : u ∈ t.dag.atEvent c) :
      before (stamp c t) u = t.dag.past u := by simp [before,stamp,hu]
  simp only [graph,raw mem]
  refine filter_eq_self.mpr fun u hu ↦ ⟨t.dag.ranked hu,?_⟩
  rw [raw (t.dag.event_closed c j mem hu)]
  exact t.dag.trans hu

theorem action_at (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : j ∈ t.dag.atEvent (i.val+1)) :
    some (act (stamp (i.val+1) t) j) = Roster.eventAt t.log j := by
  obtain ⟨_,v,log,issued⟩ := aligned run up
  have seen : j ∈ v.seen := v.net.dag.event_subset v.closed issued (log.graph.symm ▸ mem)
  simp [act,stamp,mem,log.event seen]

theorem stamp_trace (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    stamp (i.val+1) (trace (stamp (i.val+1) t) (i.val+1)) = stamp (i.val+1) t := by
  have view : (trace (stamp (i.val+1) t) (i.val+1)).dag.atEvent (i.val+1) =
      t.dag.atEvent (i.val+1) := congrArg (insert (i.val+1)) (graph_at (mem_insert_self ..))
  funext j
  let s := trace (stamp (i.val+1) t) (i.val+1)
  change (if j ∈ s.dag.atEvent (i.val+1) then some (s.dag.past j,Roster.eventAt s.log j)
    else none) = (if j ∈ t.dag.atEvent (i.val+1) then some (t.dag.past j,Roster.eventAt t.log j)
    else none)
  unfold s
  rw [view]
  by_cases mem : j ∈ t.dag.atEvent (i.val+1)
  · rw [ite_eq_left mem,ite_eq_left mem,event _ (le_event mem),action_at run up mem]
    exact congrArg (fun u ↦ some (u,Roster.eventAt t.log j)) (graph_at mem)
  rw [ite_eq_right mem,ite_eq_right mem]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
