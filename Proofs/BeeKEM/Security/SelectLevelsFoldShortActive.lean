module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortPeers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

local notation "N" => v.net

def entered (v : BeeKEM.Sample (User m) P) (s : View) (b : User m) :=
  b = v.net.creator ∨ ∃ j ∈ s, (v.net.msg j).Adds b

theorem membership (sub : s ⊆ v.seen) (live : ((N).materialize s).Member b) : entered v s b := by
  classical
  let S : Finset (User m) := univ.filter (entered v s)
  have within : Within (N) s S :=
    ⟨mem_filter.mpr ⟨mem_univ _,.inl rfl⟩, fun j hj x join ↦
      mem_filter.mpr ⟨mem_univ _,.inr ⟨j,hj,join⟩⟩⟩
  exact (mem_filter.mp (within.member v.honest sub live)).2

theorem persists (sub : s ⊆ v.seen) (on : entered v s b)
    (keep : ∀ j ∈ s, ¬ ((N).msg j).Removes b) : ((N).materialize s).Member b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := (N).dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub)
      have active : ((N).materialize ((N).dag.prior s)).Member b ∨
          ∃ j ∈ (N).dag.batch s, ((N).msg j).Adds b := by
        have pass := fun h ↦ prev h fun j hj ↦ keep j (lt.1 hj)
        rcases on with init|⟨j,hj,add⟩
        · exact .inl (pass (.inl init))
        rw [← (N).dag.partition s] at hj
        rcases mem_union.mp hj with seen|now
        · exact .inl (pass (.inr ⟨j,seen,add⟩))
        exact .inr ⟨j,now,add⟩
      by_cases event : ∃ i ∈ s, s = (N).dag.atEvent i
      · obtain ⟨i,hi,eq⟩ := event
        obtain ⟨enabled,send⟩ := v.honest _ (sub hi)
        rw [eq,DAG.prior_event,DAG.batch_event] at active
        rw [eq,Network.at_event,send,Action.apply_send,
          ← Action.applyOne_send (materialize_fits _ _).perfect enabled,← send,Batch.one_member]
        exact ⟨by simpa using active,keep i hi⟩
      have fork : (N).dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
      exact ((N).fork_membership fork b).mpr
        ⟨active,fun ⟨j,hj,rem⟩ ↦ keep j ((N).dag.batch_sub s hj) rem⟩
    rw [not_nonempty_iff_eq_empty.mp hs] at on ⊢
    rcases on with init|⟨j,hj,_⟩
    · simp [Network.start,Tree.Member,Tree.createGroup,Tree.key,init]
    contradiction

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
