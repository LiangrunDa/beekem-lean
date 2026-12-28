module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {Ω : Type} {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}
    {k p : Nat} {watch : Watch} {s : Rules U P n h} {tr : Transcript U}
    {D : Data U Ω P n} {x : Ω} {out : Public.Root U P → Bits n}
    {t : Nat → Bits n} {w : Nat → Bool}

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

theorem Outcome.wallet (ok : Outcome (D.publicInputs x) k out t w a b xs p watch s tr) :
    ∃ prior more,
      tr.guess = s.guess (prior ++ more) ∧
      (BeePred tr.dag k tr.log ↔ challengeCount tr.log = 0 ∨
        Ready k (us) (s.late prior).times (s.late prior).expose) ∧
      (∀ j, 0 < j → j ≤ p+1 → observe p watch j = true →
        ∃ snap, Sum.inl (.snapshot snap) ∈ prior ∧ snap.seen = earlyView j ∧
          snap.held = earlyPairs D x a j k) ∧
      (∀ u, (∃ v, Query.compromise u v ∈ tr.log ∧ Seen (us) e v) ↔
        u ∈ us ∧ (s.late prior).expose u = true) ∧
      ∀ u ∈ us, (s.late prior).expose u = true →
        ∃ snap lo, Sum.inl (.snapshot snap) ∈ more ∧ Seen (us) e snap.seen ∧
          e + (us).length ≤ lo ∧
          (0 < k → k ≤ (s.late prior).times u →
            snap.held = latestPairs D x u (lo + (s.late prior).times u) k) := by
  obtain ⟨g, d, done, eq⟩ := ok
  let I := D.publicInputs x
  let prior := gathered I k out t w a b xs p watch s g
  let plan := s.late prior
  let used := spent (counter a e) (us)
  let ys := (wave I k out t w a b xs p watch s g).1
  let prefixLog := head a b xs p watch ys
  let suffix := responses I k out t w (some d, used) (challengeCount prefixLog) (moves plan.times (us))
  let last := rolled I plan.times d (us)
  let extra := suffix ++ snapshots I k ((us).filter plan.expose) last
  refine ⟨prior, extra, eq, done.predicate k, ?_, fun _ ↦ done.late_iff, ?_⟩
  · intro j pos le chosen
    have early : Sum.inl (.snapshot (I.snapshot (some (solo I a j)) k a)) ∈
        earlyReplies (n := n) I k a (observe p watch) (p+1) := early_present I k a _ pos le chosen
    obtain ⟨tail, cut⟩ := setup_split a b xs p watch
    refine ⟨I.snapshot (some (solo I a j)) k a, ?_, early_held D x a j k pos⟩
    unfold prior gathered start
    rw [cut, responses_split, early_responses]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_left _ early)))
  · intro u mem chosen
    obtain ⟨lo, rotated, _⟩ := done.rotated mem
    refine ⟨I.snapshot (some last) k u, lo, ?_, done.seen mem, ?_,
      fun pos le ↦ rotated.held D x rfl pos le⟩
    · exact List.mem_append_right _
        (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨mem, chosen⟩, rfl⟩)
    · obtain ⟨group, before, rank, _, _⟩ := rotated
      have lt : (us).length-1 < (us).length := by simp
      have latest := (done.timeline.joined.sent _ _ (item e lt)).1
      rw [← before] at latest
      have bound : e + ((us).length-1) < group.rank := lt_nextId (group.sub _ latest)
      omega

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
