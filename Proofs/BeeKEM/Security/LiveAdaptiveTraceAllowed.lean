module

public import Proofs.BeeKEM.Security.LiveAdaptiveTraceLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wide Wide.Select

variable {m q p : Nat} {a b x y u : User m} {xs : List (User m)} {watch : Watch}
    {i : Wide.Slot q} {tr : Transcript (User m)} {I : Public.Inputs (User m) P}

namespace Trace

variable {g d z : Public.Group (User m) P} {ys qs : List (Query (User m))} {c : Nat}
    (run : Trace I a b xs p watch g d z ys qs tr)
    (hc : Query.challenge u c (i.val+1) ∈ tr.log)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

include run hc

theorem interval :
    ∃ lo : Wide.Slot q, lo.val = p+2 ∧ Interval.Recovery tr.dag tr.log lo i a := by
  have hit := run.member hc
  have high := run.bound hc
  obtain ⟨lo, val, recov⟩ := run.prefixValid.interval (i := i) ⟨u, hit⟩
  have small : lo.val ≤ i.val := recov.ordered
  refine ⟨lo, val, recov.ordered, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run.log]
    exact List.mem_append_left _ recov.rotated
  · intro j lt y up
    change j.val < lo.val at lt
    exact recov.earlier j lt y (run.update (Nat.succ_pos _) (by omega) up)
  · intro j lj jr y up ne
    change j.val ≤ i.val at jr
    exact recov.sent j lj jr y (run.update (Nat.succ_pos _) (by omega) up) ne
  · intro j lj jr y up ne l past x add
    change j.val ≤ i.val at jr
    by_cases zero : l = 0
    · omega
    have ranked := tr.dag.ranked past
    exact recov.joins j lj jr y (run.update (Nat.succ_pos _) (by omega) up) ne l past x
      (run.add (by omega) (by omega) add)
  · intro y s leak
    rw [run.log, List.mem_append] at leak
    rcases leak with earlier | later
    · obtain ⟨rfl, j, _, bound, _, rfl⟩ :=
        run.batch.compromised run.timeline.prepared.distinct earlier
      refine .inr ⟨rfl, fun op mem _ ↦ ?_⟩
      have := (Finset.mem_Ico.mp mem).2
      omega
    · exact .inl ⟨run.snapshot hc later, fun _ _ _ seen _ add up gt ↦
        run.ordered hc later seen add up gt⟩

theorem allows (role : a = x ∨ a = y) : (options x y xs.length).AllowsGap i tr := by
  obtain ⟨lo, val, ready⟩ := run.interval hc
  have hit := run.member hc
  have bound := run.bound hc
  obtain ⟨low, high, _⟩ := List.mem_zipIdx hit
  let j := i.val + 1 - e
  have lt : j < xs.length+2 := by
    rw [List.length_cons, List.length_cons] at high
    unfold j
    omega
  let box : Fin (half xs.length+1) := ⟨j/2, by unfold half; omega⟩
  refine Rejoin.Options.combined (T := fun j : Fin (half xs.length + 1) ↦
    Interval.Offsets.either x y (xs.length + 1 + 2*j.val)) (j := box) ?_
  apply Interval.Offsets.either_allows ready role
  · change lo.val + (xs.length+1+2*(j/2)) = i.val ∨
      lo.val + (xs.length+1+2*(j/2)+1) = i.val
    unfold j
    unfold target at low ⊢
    omega
  · rw [val]
    intro who update
    unfold target at low
    apply run.prefixValid.silent who
    exact run.update (by omega) (by omega) update

end Trace

theorem Outcome.covers {k : Nat} (run : Outcome I a b xs p watch tr) (role : a = x ∨ a = y)
    (score : Screen.Accept k i.val (Public.visible tr)) :
    (options x y xs.length).AllowsGap i tr := by
  obtain ⟨_, _, _, _, _, trace⟩ := run
  obtain ⟨u, c, hc⟩ := score.2.1
  exact trace.allows (u := u) (c := c) hc role

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
