module

public import Proofs.BeeKEM.Security.LiveAdaptiveTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Individual (Valid head)

namespace Trace

variable [DecidableEq U] {I : Public.Inputs U P} {a b x y : U} {xs : List U}
    {p i j c : Nat} {watch : Watch} {g d z : Public.Group U P}
    {ys qs : List (Query U)} {tr : Transcript U}
    (run : Trace I a b xs p watch g d z ys qs tr)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "front" => head a b xs p watch ys

include run

theorem prior (hit : (x,i) ∈ (us).zipIdx e) : tr.dag.past i = g.seen := by
  rw [run.dag]
  have sent := run.timeline.joined.sent _ _ hit
  exact (run.rest.advance.old.old.past _ sent.1).trans sent.2.2

theorem prefixValid : Valid a b xs p watch {tr with log := front} := by
  apply run.batch.valid (tail := []) run.timeline.prepared.distinct
  · exact (List.append_nil _).symm
  · intro q mem; contradiction
  · intro u i hit
    change p+3 ∈ tr.dag.past i
    rw [run.prior hit]
    exact run.timeline.prepared.active

theorem ask (hc : Query.challenge x c i ∈ tr.log) : Query.challenge x c i ∈ front :=
  (List.mem_append.mp (run.log ▸ hc)).resolve_right run.rest.noChallenge

theorem member (hc : Query.challenge x c i ∈ tr.log) : (x,i) ∈ (us).zipIdx e :=
  run.batch.classify run.timeline.prepared.distinct (run.ask hc)

theorem bound (hc : Query.challenge x c i ∈ tr.log) : i < d.rank := by
  rw [run.timeline.joined.rank]
  exact (List.mem_zipIdx (run.member hc)).2.1

theorem update (pos : 0 < j) (lt : j < d.rank) (up : Query.update y j ∈ tr.log) :
    Query.update y j ∈ front := by
  rw [run.log, List.mem_append] at up
  exact up.resolve_right fun tail ↦ lt.not_ge ((run.rest.rotated tail).resolve_left pos.ne')

theorem add (pos : 0 < j) (lt : j < d.rank) (ad : Query.add x y j ∈ tr.log) :
    Query.add x y j ∈ front := by
  rw [run.log, List.mem_append] at ad
  exact ad.resolve_right fun tail ↦ lt.not_ge ((run.rest.added tail).resolve_left pos.ne')

theorem snapshot {v : View} (hc : Query.challenge x c i ∈ tr.log)
    (leak : Query.compromise y v ∈ qs) : i ∈ v := by
  obtain ⟨mem, seen⟩ := run.rest.snapshot leak
  apply seen
  rw [run.timeline.joined.synced y mem]
  exact (run.timeline.joined.sent _ _ (run.member hc)).1

theorem ordered {v : View} {u : U} {l : Nat} (hc : Query.challenge x c i ∈ tr.log)
    (leak : Query.compromise y v ∈ qs) (seen : j ∈ v)
    (ad : Query.add u y j ∈ tr.log) (up : Query.update y l ∈ tr.log) (later : i < l) :
    j < l := by
  rw [run.log, List.mem_append] at ad up
  rcases ad with early | late
  · have old : j < e := (run.batch.classify run.timeline.prepared.distinct early).2
    exact (old.trans_le (List.mem_zipIdx (run.member hc)).1).trans later
  rcases up with before | after
  · have changed : (Status.afterRound (us) front).updated y :=
      ⟨x, c, i, l, run.ask hc, before, later⟩
    rw [run.rest.earlier leak late seen changed]
    omega
  · exact run.rest.ordered leak late after seen (by omega)

end Trace

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
