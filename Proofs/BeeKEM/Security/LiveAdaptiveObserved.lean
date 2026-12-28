module

public import Proofs.BeeKEM.Security.LiveAdaptiveBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} [DecidableEq U] {a b : U} {xs : List U} {p : Nat} {g : Public.Group U P}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (lock : U → Bool) (read : Choice U P n)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "ctr" => counter a (target p xs.length)

theorem observed_round (h : Prepared a b xs p g) (hs : List (Response U P n)) :
    let asks := send ctr (us) ++ relay (us) ctr ((us).zipIdx e)
    let z := online I k out t w lock read (some g, ∅) 0 hs asks
    let pair := window I out t w lock read ctr (g.net.materialize g.seen) g e 0 hs (us)
    ∃ d, Timeline I a b xs p g d ∧
      Run I k (some g, ∅) z.1 (some d, spent ctr (us))
        (pair.1 ++ relayLog (us) ctr ((us).zipIdx e)) ∧
      z.2 = hs ++ pair.2 ++ receipts (us) ((us).zipIdx e) := by
  intro asks z pair
  let members := a :: b :: xs
  let num := target p xs.length
  let c := counter a num
  have ready : ∀ x ∈ members, g.count x + 1 = c x ∧ g.inbox x = g.seen := by
    intro x hx
    refine ⟨?_, h.sync x hx⟩
    by_cases eq : x = a
    · subst x; simp [c, counter, h.count, h.rank, num]
    · simp [c, counter, eq, h.others x eq]
  have active : Rejoin.Active g.seen members g :=
    ⟨h.fixed.base, h.fixed.later, h.fixed.memberAt, h.fixed.received⟩
  obtain ⟨j, sent, staged⟩ := stage I k active h.rank rfl ready h.distinct (List.Subset.refl members)
  obtain ⟨d, after, done⟩ := staged.join I k h.distinct
  have old := Recovery.Trail.of_feed I k g ∅ (sent.append after).state
  let left := online I k out t w lock read (some g, ∅) 0 hs (send c members)
  let rows := members.zipIdx num
  have state : feed I k (some g, ∅) left.1 = (some j, spent c members) :=
    (route_record I k (replay I k out t w lock read (some g, ∅) 0 hs (send c members)).1
      (some g, ∅)).1.symm.trans sent.state
  have parts := window_replay I k out t w lock read 0 hs h.waiting (fun u m ↦ (ready u m).1)
  dsimp only at parts
  rw [h.rank] at parts
  have beginRun : Run I k (some g, ∅) left.1 (some j, spent c members) pair.1 :=
    ⟨state, parts.1⟩
  have noRead : challengeCount (record I k (some j, spent c members) (relay members c rows)) = 0 := by
    rw [after.log]
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
    exact Bool.false_ne_true
  have unique : (rows.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have eq : z = (left.1 ++ relay members c rows, left.2 ++ receipts members rows) := by
    unfold z asks
    rw [appended, state, unchanged _ _ _ _ _ _ _ _ _ _ _ noRead,
      relay_responses I k out t w _ _ h.distinct staged.active unique staged.pending]
  rw [eq]
  exact ⟨d, ⟨h, done, old⟩, beginRun.append after, congrArg (· ++ receipts members rows) parts.2⟩

def start (a b : U) (xs : List U) (p : Nat) (watch : Watch) : List (Response U P n) :=
  .inl (.ready I.initial) :: responses I k out t w (none, ∅) 0 (setup a b p watch xs)

def round (a b : U) (xs : List U) (p : Nat) (watch : Watch) (g : Public.Group U P) :=
  window I out t w lock read (counter a (target p xs.length)) (g.net.materialize g.seen)
    g (target p xs.length) 0 (start I k out t w a b xs p watch) (a :: b :: xs)

variable (p)

theorem observed_initial (watch : Watch) (good : (us).Nodup) :
    let z := online I k out t w lock read (none, ∅) 0 [.inl (.ready I.initial)]
      (initial a b xs p watch)
    ∃ g d, Timeline I a b xs p g d ∧
      let pair := round I k out t w lock read a b xs p watch g
      Run I k (none, ∅) z.1 (some d, spent ctr (us))
        (setupLog a b p watch xs ++ (pair.1 ++ relayLog (us) ctr ((us).zipIdx e))) ∧
      z.2 = start I k out t w a b xs p watch ++ pair.2 ++ receipts (us) ((us).zipIdx e) := by
  intro z
  obtain ⟨g, first, ready⟩ := prepare I k p watch good
  have noRead : challengeCount (record I k (none, ∅) (setup a b p watch xs)) = 0 := by
    rw [first.log, setup_count good]
  obtain ⟨d, ok, trace, eq⟩ := observed_round I k out t w lock read ready
    (start I k out t w a b xs p watch)
  unfold z initial
  rw [appended, unchanged _ _ _ _ _ _ _ _ _ _ _ noRead]
  dsimp only
  rw [first.state, noRead]
  exact ⟨g, d, ok, first.append trace, eq⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
