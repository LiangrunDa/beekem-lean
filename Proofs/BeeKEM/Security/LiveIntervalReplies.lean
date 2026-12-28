module

public import Proofs.BeeKEM.Security.LiveIntervalWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n p : Nat} [DecidableEq U] {a b : U} {xs : List U} {watch : Watch}
    {g : Public.Group U P} (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

def earlyReplies (a : U) (watch : Watch) : Nat → List (Response U P n)
  | 0 => [.inl (.created a (I.initial a))]
  | j+1 => earlyReplies a watch j ++ [.inl (.published (j+2) (Round.entry I (solo I a j) a))] ++
      if watch (j+1) then [.inl (.snapshot (I.snapshot (some (solo I a (j+1))) k a))] else []

theorem early_responses (a : U) (watch : Watch) (l : Nat) :
    responses I k out t w (none, ∅) 0 (warm a watch l) = earlyReplies I k a watch l := by
  induction l with
  | zero => rfl
  | succ j ih =>
    have leader := solo_leader I a j
    have wait : Round.Waiting (solo I a j).seen
        ((solo I a j).net.materialize (solo I a j).seen) (solo I a j) ∅ [a] :=
      ⟨leader.distinct, leader.sync,
        fun x hx ↦ by rw [Public.Group.tree, leader.sync x hx],
        fun x hx ↦ (leader.members x).mpr hx, fun _ _ _ ↦ Finset.notMem_empty _⟩
    rw [warm, List.append_assoc, responses_split, (warm_run I k a watch j).state, ih,
      earlyReplies, List.append_assoc, List.singleton_append, List.singleton_append,
      responses, wait.publish I k, leader.count, solo_rank]
    split <;> rfl

theorem early_present (a : U) (watch : Watch) {j l : Nat} (pos : 0 < j) (le : j ≤ l)
    (take : watch j = true) :
    Sum.inl (.snapshot (I.snapshot (some (solo I a j)) k a)) ∈
      earlyReplies (n := n) I k a watch l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [earlyReplies]
    by_cases eq : j = l+1
    · subst j; simp [take]
    · exact List.mem_append_left _ (List.mem_append_left _ (ih (by omega)))

omit [DecidableEq U] in
theorem setup_split (a b : U) (xs : List U) (p : Nat) (watch : Watch) :
    ∃ tail, setup a b p watch xs = warm a (observe p watch) (p+1) ++ tail := by
  induction xs with
  | nil => rw [setup, base, List.append_assoc]; exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨rs, eq⟩ := ih
    rw [setup, eq, List.append_assoc]
    exact ⟨_, rfl⟩

theorem Prepared.waiting (h : Prepared a b xs p g) :
    Round.Waiting g.seen (g.net.materialize g.seen) g ∅ (a :: b :: xs) := by
  refine ⟨h.distinct, h.sync, ?_, fun x hx ↦ (h.members x).mpr hx,
    fun _ _ _ ↦ Finset.notMem_empty _⟩
  intro x hx
  rw [Public.Group.tree, h.sync x hx]

def middle (a b : U) (e : Nat) (g : Public.Group U P) : List (Response U P n) :=
  let tree := g.net.materialize g.seen
  [.inl (.published (e+1) (Round.entry I g a)),
   .inr (some (returned out t w 0 a e tree)),
   .inl (.published 1 (Round.entry I (Round.post I g a) b)),
   .inr (some (returned out t w 1 b (e+1) tree))]

theorem pair_responses (h : Prepared a b xs p g) :
    responses I k out t w (some g, ∅) 0 (pair a b (target p xs.length)) =
      middle I out t w a b (target p xs.length) g := by
  have first := h.waiting
  have next := first.next I
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have cnt : (Round.post I g a).count b = 0 :=
    (other_count nb (Round.message I g a)).trans (h.others b nb)
  have rank : (Round.post I g a).rank = target p xs.length+1 := (nextId_insert _).trans
    (congrArg Nat.succ h.rank)
  have left : target p xs.length+1 = g.count a + 1 := congrArg Nat.succ (h.count.trans h.rank).symm
  have right : 1 = (Round.post I g a).count b + 1 := congrArg Nat.succ cnt.symm
  have eq : pair a b (target p xs.length) =
      request a (g.count a+1) ++ request b ((Round.post I g a).count b+1) :=
    congrArg₂ (· ++ ·) (congrArg (request a) left) (congrArg (request b) right)
  rw [eq]
  simp only [request, List.cons_append, List.nil_append, responses, first.publish I k,
    first.challenge I k, next.publish I k, next.challenge I k]
  simp only [middle, Public.responseAt, Sum.map_inl, Sum.map_inr, Option.map_some, id_eq,
    Round.address, first.prior a List.mem_cons_self, next.prior b List.mem_cons_self,
    rank, cnt, h.count, h.rank]
  rfl

omit [DecidableEq U] in
theorem setup_count (good : (a :: b :: xs).Nodup) :
    challengeCount (setupLog a b p watch xs) = 0 := by
  apply List.countP_eq_zero.mpr
  intro q mem
  have ok := early good q mem
  cases q <;> first | contradiction | exact Bool.false_ne_true

theorem observed (p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    ∃ g d rest, Prepared a b xs p g ∧ Joined a b xs g.seen (target p xs.length) d ∧
      responses I k out t w (none, ∅) 0 (requests a b xs p r watch) =
        responses I k out t w (none, ∅) 0 (setup a b p watch xs) ++
        middle I out t w a b (target p xs.length) g ++ rest ++ lastTwo I k a b (finish I a b d r) := by
  obtain ⟨g, initial, ready⟩ := prepare I k p watch good
  obtain ⟨o, send, pending⟩ := fork I k ready
  obtain ⟨d, deliver, sync⟩ := join I k pending
  let us := used a b (target p xs.length)
  let start := setup a b p watch xs ++ pair a b (target p xs.length)
  let tail := exchange a b xs (target p xs.length) ++ steps a r ++ steps b r
  have left : a ∈ a :: b :: xs := List.mem_cons_self
  have right : b ∈ a :: b :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  have first := rotate.run I k us sync.toFixed left r
  have second := rotate.run I k us (rotate.fixed I sync.toFixed left r) right r
  have before : feed I k (none, ∅) (start ++ tail) = (some (finish I a b d r), us) :=
    ((initial.append send).append ((deliver.append first).append second)).state
  have split : requests a b xs p r watch = (start ++ tail) ++ close a b := by
    simp only [requests, phase, start, tail, List.append_assoc]
  obtain ⟨j, line⟩ := responses_append I k out t w (none, ∅) 0 (start ++ tail) (close a b)
  obtain ⟨l, other⟩ := responses_append I k out t w (none, ∅) 0 start tail
  have pairEq : responses I k out t w (none, ∅) 0 start =
      responses I k out t w (none, ∅) 0 (setup a b p watch xs) ++ middle I out t w a b (target p xs.length) g := by
    unfold start
    rw [responses_split, initial.state, initial.log, setup_count good]
    exact congrArg (_ ++ ·) (pair_responses I k out t w ready)
  refine ⟨g, d, responses I k out t w (feed I k (none, ∅) start) l tail, ready, sync, ?_⟩
  rw [split, line, before, other, pairEq]
  rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
