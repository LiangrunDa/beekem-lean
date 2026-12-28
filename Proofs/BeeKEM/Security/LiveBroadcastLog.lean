module

public import Proofs.BeeKEM.Security.LiveBroadcastRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave

variable {U : Type} {P : Suite}

variable {a b u x : U} {xs us : List U} {p e j r i n : Nat}
    {watch : Watch} {q : Query U}

theorem moves_only (mem : q ∈ moveLog r e us) : ∃ u i, e ≤ i ∧ q = .update u i := by
  induction us generalizing e with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨j, le, eq⟩ := turns_only _ _ _ left
      exact ⟨x, j, le, eq⟩
    obtain ⟨u, i, le, eq⟩ := ih right
    exact ⟨u, i, by omega, eq⟩

theorem challenge_count (c : U → Nat) (e : Nat) (us : List U) :
    challengeCount (records c e us) = us.length := by
  induction us generalizing e with
  | nil => rfl
  | cons u us ih =>
    simpa [challengeCount, records, receipt, List.countP_cons, Query.isChallenge] using congrArg Nat.succ (ih (e+1))

theorem event {u : U} (mem : u ∈ us) (e : Nat) : ∃ j, (u,j) ∈ us.zipIdx e := by
  have seen : u ∈ (us.zipIdx e).map Prod.fst := by simpa using mem
  obtain ⟨⟨_, j⟩, hit, rfl⟩ := List.mem_map.mp seen
  exact ⟨j, hit⟩

theorem item (e : Nat) (lt : j < us.length) : (us[j],e+j) ∈ us.zipIdx e :=
  List.mem_iff_getElem.mpr ⟨j, by simpa, List.getElem_zipIdx _⟩

variable [DecidableEq U] {z : Public.Group U P}

def Entries (a b : U) (xs : List U) (p : Nat) (watch : Watch) (z : Public.Group U P) :
    Query U → Prop
  | .add _ y d => y ≠ a ∧ d < target p xs.length
  | .update y d =>
    (y = a ∧ (d ≤ p+1 ∨ d = p+3)) ∨ (y,d) ∈ (a :: b :: xs).zipIdx (target p xs.length) ∨
      target p xs.length + (a :: b :: xs).length ≤ d
  | .challenge y ctr d =>
    (y,d) ∈ (a :: b :: xs).zipIdx (target p xs.length) ∧ ctr = counter a (target p xs.length) y
  | .compromise y s => Previous a p watch y s ∨ y ∈ a :: b :: xs ∧ s = z.inbox y
  | _ => True

theorem entries (good : (a :: b :: xs).Nodup)
    (mem : q ∈ log a b xs p r watch z) : Entries a b xs p watch z q := by
  simp only [log, sessionLog, List.mem_append] at mem
  rcases mem with ((setup | (round | relay)) | moves) | leaks
  · have ok := early good _ setup
    cases q with
    | add => exact ok
    | update => exact .inl ⟨ok, initial_rows setup⟩
    | compromise => exact .inl ok
    | _ => simp only [Early, Entries] at ok ⊢
  · obtain ⟨⟨u,i⟩, hit, one⟩ := List.mem_flatMap.mp round
    simp only [receipt, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact .inr (.inl hit)
    · exact ⟨hit, rfl⟩
  · obtain ⟨⟨u,i⟩, _, sent⟩ := List.mem_flatMap.mp relay
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
    trivial
  · obtain ⟨_, _, le, rfl⟩ := moves_only moves
    exact .inr (.inr le)
  · obtain ⟨_, hit, rfl⟩ := List.mem_map.mp leaks
    exact .inr ⟨hit, rfl⟩

theorem base_mem (mem : q ∈ baseLog a b p watch) :
    q ∈ log a b xs p r watch z := by
  have seen : q ∈ setupLog a b p watch xs := by
    induction xs with
    | nil => exact mem
    | cons x xs ih => exact List.mem_append_left _ ih
  simp [log, sessionLog, seen]

theorem early_mem (pos : 0 < j) (le : j ≤ p+1) :
    Query.update a j ∈ log a b xs p r watch z ∧
    (observe p watch j = true → Query.compromise a (earlyView j) ∈ log a b xs p r watch z) := by
  have ok := warm_mem a (observe p watch) pos le
  exact ⟨base_mem (List.mem_append_left _ (List.mem_append_left _ ok.1)),
    fun h ↦ base_mem (List.mem_append_left _ (List.mem_append_left _ (ok.2 h)))⟩

theorem before_repair :
    Query.compromise a (earlyView (p+1)) ∈ log a b xs p r watch z :=
  (early_mem (Nat.succ_pos p) le_rfl).2 (by simp [observe])

theorem recovered : Query.update a (p+3) ∈ log a b xs p r watch z :=
  base_mem (by simp [baseLog, sentLog])

theorem sent (hit : (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length)) :
    Query.challenge u (counter a (target p xs.length) u) i ∈ log a b xs p r watch z ∧
    Query.update u i ∈ log a b xs p r watch z := by
  have left {q : Query U} (mem : q ∈ receipt u (counter a (target p xs.length) u) i) :
      q ∈ log a b xs p r watch z :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(u,i), hit, mem⟩))))
  exact ⟨left (by simp [receipt]), left (by simp [receipt])⟩

theorem delivered (good : (a :: b :: xs).Nodup) (fromUser : u ∈ a :: b :: xs)
    (toUser : x ∈ a :: b :: xs) (ne : x ≠ u) :
    Query.deliver u (counter a (target p xs.length) u) x ∈ log a b xs p r watch z := by
  obtain ⟨j, hit⟩ := event fromUser (target p xs.length)
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,j), hit,
      List.mem_map.mpr ⟨x, good.mem_erase_iff.mpr ⟨ne, toUser⟩, rfl⟩⟩))))

theorem exposed (mem : u ∈ a :: b :: xs) :
    Query.compromise u (z.inbox u) ∈ log a b xs p r watch z :=
  List.mem_append_right _ (List.mem_map.mpr ⟨u, mem, rfl⟩)

theorem count (good : (a :: b :: xs).Nodup) :
    challengeCount (log a b xs p r watch z) = (a :: b :: xs).length := by
  let users := a :: b :: xs
  let num := target p xs.length
  let ctr := counter a num
  have noDelivery : challengeCount (relayLog users ctr (users.zipIdx num)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
    exact Bool.false_ne_true
  have noAfter : challengeCount (moveLog r (num+users.length) users) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, _, rfl⟩ := moves_only mem
    exact Bool.false_ne_true
  have noLeak : challengeCount (exposeLog z users) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  have append (ls rs : List (Query U)) :
      challengeCount (ls ++ rs) = challengeCount ls + challengeCount rs := List.countP_append
  change challengeCount (setupLog a b p watch xs ++ (records ctr num users ++
    relayLog users ctr (users.zipIdx num)) ++ moveLog r (num+users.length) users ++ exposeLog z users) = _
  rw [append, append, append, append, setup_count good, noDelivery, noAfter, noLeak, challenge_count]
  simp [users]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
