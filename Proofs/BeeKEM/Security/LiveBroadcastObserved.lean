module

public import Proofs.BeeKEM.Security.LiveBroadcastReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n p : Nat} [DecidableEq U] {a b : U} {xs : List U} {g : Public.Group U P}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

def snapshots (us : List U) (z : Public.Group U P) : List (Response U P n) :=
  us.map fun u ↦ .inl (.snapshot (I.snapshot (some z) k u))

def middle (g : Public.Group U P) (us : List U) (c : U → Nat) (e : Nat) :=
  answers I out t w c (g.net.materialize g.seen) g e 0 us ++ receipts us (us.zipIdx e)

theorem middle_responses (h : Prepared a b xs p g) :
    let us := a :: b :: xs
    let e := target p xs.length
    let c := counter a e
    responses I k out t w (some g, ∅) 0 (send c us ++ relay us c (us.zipIdx e)) =
      middle I out t w g us c e := by
  intro us e c
  have ready : ∀ x ∈ us, g.count x + 1 = c x ∧ g.inbox x = g.seen := by
    intro x hx
    refine ⟨?_, h.sync x hx⟩
    by_cases eq : x = a
    · subst x; simp [c, counter, h.count, h.rank, e]
    · simp [c, counter, eq, h.others x eq]
  have active : Rejoin.Active g.seen us g :=
    ⟨h.fixed.base, h.fixed.later, h.fixed.memberAt, h.fixed.received⟩
  obtain ⟨j, sent, staged⟩ := stage I k active h.rank rfl ready h.distinct (List.Subset.refl us)
  have unique : ((us.zipIdx e).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have read := sent_responses I k out t w 0 h.waiting (fun u hu ↦ (ready u hu).1)
  rw [h.rank] at read
  rw [responses_split, sent.state, read, relay_responses I k out t w _ _
    h.distinct staged.active unique staged.pending]
  rfl

theorem observed (p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    let us := a :: b :: xs
    let e := target p xs.length
    ∃ g d between rest, Timeline I a b xs p g d ∧
      responses I k out t w (none, ∅) 0 (requests a b xs p r watch) =
        earlyReplies I k a (observe p watch) (p+1) ++ between ++
        middle I out t w g us (counter a e) e ++ rest ++ snapshots I k us (rolled I r d us) := by
  intro us e
  let ctr := counter a e
  let msgs := send ctr us ++ relay us ctr (us.zipIdx e)
  let setupReq := setup a b p watch xs
  let used := spent ctr us
  obtain ⟨g, start, ready⟩ := prepare I k p watch good
  obtain ⟨d, sync, joined⟩ := before I k ready
  have old : Recovery.Trail g d := Recovery.Trail.of_feed I k g ∅ sync.state
  have turns := rolled.run I k used r joined.active (List.Subset.refl us)
  let z := rolled I r d us
  have final : feed I k (none, ∅) (session a b xs p r watch) = (some z, used) :=
    ((start.append sync).append turns).state
  obtain ⟨j, after⟩ := responses_append I k out t w (none, ∅) 0 (session a b xs p r watch) (expose us)
  obtain ⟨i, suffix⟩ := responses_append I k out t w (none, ∅) 0 (setupReq ++ msgs) (moves r us)
  obtain ⟨tail, split⟩ := setup_split a b xs p watch
  have initial : ∃ between, responses I k out t w (none, ∅) 0 setupReq =
      earlyReplies I k a (observe p watch) (p+1) ++ between := by
    unfold setupReq
    rw [split, responses_split, early_responses]
    exact ⟨_, rfl⟩
  obtain ⟨between, prefixEq⟩ := initial
  have head : responses I k out t w (none, ∅) 0 (setupReq ++ msgs) =
      earlyReplies I k a (observe p watch) (p+1) ++ between ++ middle I out t w g us ctr e := by
    rw [responses_split, prefixEq, start.state, start.log, setup_count good, Nat.add_zero]
    exact congrArg (_ ++ ·) (middle_responses I k out t w ready)
  have whole : responses I k out t w (none, ∅) 0 (session a b xs p r watch) = _ := suffix
  refine ⟨g, d, between,
    responses I k out t w (feed I k (none, ∅) (setupReq ++ msgs)) i (moves r us),
    ⟨ready, joined, old⟩, ?_⟩
  rw [requests, after, final, whole, head, expose_responses]
  rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
