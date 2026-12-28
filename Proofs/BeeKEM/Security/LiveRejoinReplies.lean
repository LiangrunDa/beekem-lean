module

public import Proofs.BeeKEM.Security.LiveRejoinFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave IdealSecret
open Live.Wave.Return (removed restored back)

variable {U : Type} {P : Suite}

variable {n p : Nat} [DecidableEq U] {a b : U} {xs : List U} {watch : Watch}
    {g : Public.Group U P} (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

theorem Duo.waiting (h : Duo a b g) :
    Round.Waiting g.seen (g.net.materialize g.seen) g ∅ [a,b] := by
  have sync : ∀ x ∈ [a,b], g.inbox x = g.seen := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.mine
    · exact h.other
  refine ⟨h.distinct, sync, ?_, h.active.memberAt, fun _ _ _ ↦ Finset.notMem_empty _⟩
  intro x hx
  rw [Public.Group.tree, sync x hx]

theorem pair_responses {e : Nat} (h : Duo a b g) (id : g.rank = e) :
    responses I k out t w (some g, ∅) 0 (pair a b (e)) =
      middle I out t w a b (e) g := by
  have first := h.waiting
  have next := first.next I
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have cnt : (Round.post I g a).count b = 0 :=
    (other_count nb (Round.message I g a)).trans h.zero
  have rank : (Round.post I g a).rank = e+1 := (nextId_insert _).trans
    (congrArg Nat.succ id)
  have left : e+1 = g.count a + 1 := congrArg Nat.succ (h.count.trans id).symm
  have right : 1 = (Round.post I g a).count b + 1 := congrArg Nat.succ cnt.symm
  have eq : pair a b (e) =
      request a (g.count a+1) ++ request b ((Round.post I g a).count b+1) :=
    congrArg₂ (· ++ ·) (congrArg (request a) left) (congrArg (request b) right)
  rw [eq]
  simp only [request, List.cons_append, List.nil_append, responses, first.publish I k,
    first.challenge I k, next.publish I k, next.challenge I k]
  simp only [middle, Public.responseAt, Sum.map_inl, Sum.map_inr, Option.map_some, id_eq,
    Round.address, first.prior a List.mem_cons_self, next.prior b List.mem_cons_self,
    rank, cnt, h.count, id]
  rfl

def report (a b : U) (g : Public.Group U P) : List (Response U P n) :=
  [.inl (.published (g.rank+1) ((removed a b g).entry g.rank)),
   .inl (.published (g.rank+2) ((restored I a b g).entry (g.rank+1))),
   .inl (.delivered (g.rank+1))]

theorem cycle_responses (h : Duo a b g) (j : Nat) :
    responses I k out t w (some g, ∅) j (cycle a b g.rank) = report I a b g := by
  have id : (removed a b g).rank = g.rank+1 := nextId_insert _
  have count : (removed a b g).count a = g.rank+1 :=
    (g.count_new a _).trans (congrArg Nat.succ h.count)
  simp only [cycle, responses, h.remove_step I k, h.add_step I k, h.receive_step I k]
  simp only [report, h.count, count, id]
  rfl

def reports (a b : U) (g : Public.Group U P) : Nat → List (Response U P n)
  | 0 => []
  | l+1 => reports a b g l ++ report I a b (loop I a b g l)

theorem all_responses (h : Duo a b g) (l : Nat) :
    responses I k out t w (some g, ∅) 0 (cycles a b g.rank l) = reports I a b g l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [cycles, reports, responses_split, ih, (loop.trace I k h l).state,
      ← loop.rank I a b g l, cycle_responses _ _ _ _ _ (loop.ready I h l)]

omit [DecidableEq U] in
theorem before_count {e l : Nat} (good : (a :: b :: xs).Nodup) :
    challengeCount (setupLog a b p watch xs ++ cyclesLog a b e l) = 0 := by
  apply List.countP_eq_zero.mpr
  intro q mem
  rcases List.mem_append.mp mem with setup | turns
  · have ok := early good q setup
    cases q <;> first | contradiction | exact Bool.false_ne_true
  · obtain ⟨_, _, form⟩ := cycles_only turns
    rcases form with rfl | rfl | rfl <;> exact Bool.false_ne_true

theorem observed (p l r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup) :
    ∃ g d rest, Prepared a b xs p g ∧
      Joined a b [] (loop I a b g l).seen (index p xs.length l) d ∧
      responses I k out t w (none, ∅) 0 (requests a b xs p l r watch) =
        responses I k out t w (none, ∅) 0 (setup a b p watch xs) ++
        reports I a b g l ++ middle I out t w a b (index p xs.length l) (loop I a b g l) ++
        rest ++ lastTwo I k a b (finish I a b d r) := by
  obtain ⟨g, initial, ready⟩ := prepare I k p watch good
  let z := loop I a b g l
  let e := index p xs.length l
  have changes := loop.trace I k (prepared ready) l
  rw [ready.rank] at changes
  have pairReady := loop.ready I (prepared ready) l
  have eq : z.rank = e := by rw [loop.rank, ready.rank]; rfl
  obtain ⟨o, send, pending⟩ := pairReady.fork I k eq
  obtain ⟨d, deliver, sync⟩ := join I k pending
  let us := used a b e
  let start := setup a b p watch xs ++ cycles a b (target p xs.length) l ++ pair a b e
  let tail := exchange a b [] e ++ steps a r ++ steps b r
  have left : a ∈ [a,b] := List.mem_cons_self
  have right : b ∈ [a,b] := List.mem_cons_of_mem _ List.mem_cons_self
  have first := Active.rotations I k us sync.toActive left r
  have second := Active.rotations I k us (Active.rotated I sync.toActive left r) right r
  have before : feed I k (none, ∅) (start ++ tail) = (some (finish I a b d r), us) :=
    (((initial.append changes).append send).append ((deliver.append first).append second)).state
  have split : requests a b xs p l r watch = (start ++ tail) ++ close a b := by
    simp only [requests, phase, start, tail, List.append_assoc, e]
  obtain ⟨j, line⟩ := responses_append I k out t w (none, ∅) 0 (start ++ tail) (close a b)
  obtain ⟨v, other⟩ := responses_append I k out t w (none, ∅) 0 start tail
  have pairEq : responses I k out t w (none, ∅) 0 start =
      responses I k out t w (none, ∅) 0 (setup a b p watch xs) ++
      reports I a b g l ++ middle I out t w a b e z := by
    unfold start
    have prev := initial.append changes
    rw [responses_split, prev.state, prev.log, before_count good, Nat.add_zero,
      pair_responses I k out t w pairReady eq, responses_split, initial.state, initial.log,
      setup_count good, Nat.add_zero, ← ready.rank, all_responses I k out t w (prepared ready)]
  refine ⟨g, d, responses I k out t w (feed I k (none, ∅) start) v tail, ready, sync, ?_⟩
  rw [split, line, before, other, pairEq]
  rfl

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
