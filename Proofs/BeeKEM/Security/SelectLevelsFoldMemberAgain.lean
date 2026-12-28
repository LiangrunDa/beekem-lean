module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

private theorem member_step {N : Network (User m) P} {K : Keys P} {ops : Nat → Action (User m) P}
    {all : View} (honest : N.Honest K ops all) (sub : s ⊆ all)
    (nonempty : s.Nonempty) (live : (N.materialize s).Member b) :
    ((N.materialize (N.dag.prior s)).Member b ∨
      ∃ d ∈ N.dag.batch s, (N.msg d).Adds b) ∧
      ¬ ∃ d ∈ N.dag.batch s, (N.msg d).Removes b := by
  by_cases event : ∃ d ∈ s, s = N.dag.atEvent d
  · obtain ⟨d,hd,eq⟩ := event
    obtain ⟨enabled,sent⟩ := honest _ (sub hd)
    rw [eq,Network.at_event,sent,Action.apply_send,
      ← Action.applyOne_send (materialize_fits _ _).perfect enabled,← sent,Batch.one_member] at live
    rw [eq,DAG.prior_event,DAG.batch_event]
    simpa using live
  exact (N.fork_membership ⟨nonempty,fun d hd he ↦ event ⟨d,hd,he⟩⟩ b).mp live

theorem rejoined (sub : s ⊆ v.seen) (hj : j ∈ s) (del : (v.net.msg j).Removes b)
    (live : (v.net.materialize s).Member b) :
    ∃ d ∈ s, j < d ∧ (v.net.msg d).Adds b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have nonempty : s.Nonempty := ⟨_,hj⟩
    obtain ⟨on,kept⟩ := member_step v.honest sub nonempty live
    have earlier : j ∈ v.net.dag.prior s :=
      (mem_union.mp ((v.net.dag.partition s).symm ▸ hj)).resolve_right fun h ↦ kept ⟨_,h,del⟩
    rcases on with prev|⟨d,hd,join⟩
    · have lt := v.net.dag.prior_lt nonempty
      obtain ⟨d,hd,later,join⟩ := ih _ lt (lt.1.trans sub) earlier prev
      exact ⟨d,lt.1 hd,later,join⟩
    exact ⟨d,v.net.dag.batch_sub s hd,v.net.dag.ranked (v.net.dag.before_batch earlier hd),join⟩

theorem removal_info (hj : j ∈ v.seen) (del : (v.net.msg j).Removes b) :
    (v.ops j).Removes b ∧ (v.net.materialize (v.net.dag.past j)).Member b := by
  obtain ⟨enabled,sent⟩ := v.honest j hj
  rw [sent] at del
  cases act : v.ops j with
  | remove a x =>
    rw [act] at enabled del
    have eq : b = x := del
    exact ⟨eq,eq.symm ▸ enabled.2⟩
  | _ => simp [act,Action.send,Message.Removes] at del

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
