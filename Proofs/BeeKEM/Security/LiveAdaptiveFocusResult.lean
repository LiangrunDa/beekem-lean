module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusContest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wide

variable {n : Nat} [DecidableEq U] {a b : U} {xs us : List U}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

theorem answer_slot (c : U → Nat) (tree : Tree U P) (g : Public.Group U P)
    (e d : Nat) (tail : List (Response U P n)) (j : Nat) (lt : j < us.length) :
    (answers I out t w c tree g e d us ++ tail)[2*j+1]? =
      some (.inr (some (returned out t w (d+j) us[j] (e+j) tree))) := by
  induction us generalizing g e d j with
  | nil => contradiction
  | cons u us ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2 * (j+1) + 1 = 2 * j + 1 + 2 by omega,
        show d + (j+1) = d+1+j by omega, show e + (j+1) = e+1+j by omega]
      exact ih _ (e+1) (d+1) j (Nat.lt_of_succ_lt_succ lt)

variable (p r : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup)
    (j : Fin (a :: b :: xs).length) (vote : Bits n → Bool)

include good

theorem response_slot :
    let u := (a :: b :: xs)[j.val]
    let e := target p xs.length
    ∃ g, Prepared a b xs p g ∧
      (responses I k out t w (none, ∅) 0 (requests a b xs p r watch))[spot a b xs p watch j.val]? =
        some (.inr (some (returned out t w j.val u (e+j.val) (g.net.materialize g.seen)))) := by
  obtain ⟨g, start, ready⟩ := prepare I k p watch good
  refine ⟨g, ready, ?_⟩
  rw [requests, session, responses_split, responses_split, responses_split,
    start.state, start.log, setup_count good, Nat.add_zero, middle_responses I k out t w ready]
  simp only [Broadcast.middle, spot, List.append_assoc]
  rw [List.getElem?_append_right (by rw [response_length]; omega),
    response_length, Nat.add_sub_cancel_left]
  simpa only [Nat.zero_add] using
    answer_slot I out t w (counter a (target p xs.length)) (g.net.materialize g.seen) g
      (target p xs.length) 0 _ j.val j.isLt

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)

theorem contest_derived :
    let tr := (D.derived f).game.run (contest a b xs p r watch j.val vote) k w (x,t)
    let u := (a :: b :: xs)[j.val]
    let e := target p xs.length
    Reached P a b xs p r watch tr.dag tr.log ∧
      ∃ g, Prepared a b xs p g ∧ tr.guess =
        vote (returned (output D f x) t w j.val u (e+j.val) (g.net.materialize g.seen)) := by
  obtain ⟨_, _, _, _, trace⟩ := Broadcast.run (D.publicInputs x) k p r watch good
  obtain ⟨g, prepare, slot⟩ :=
    response_slot (D.publicInputs x) k (output D f x) t w p r watch good j
  let judge : Round.Judge U P n := ballot a b xs p watch j.val vote
  refine ⟨Broadcast.derived D f k p r watch good w (x,t) judge, g, prepare, ?_⟩
  refine (congrArg Transcript.guess (trace.derived t w D f x judge)).trans ?_
  simp only [judge, ballot, inspect, List.getElem?_cons_succ, slot]
  rfl

theorem contest_original :
    let tr := D.controller.source.game.run (contest a b xs p r watch j.val vote) k w (x,t)
    let u := (a :: b :: xs)[j.val]
    let e := target p xs.length
    Reached P a b xs p r watch tr.dag tr.log ∧
      ∃ g, Prepared a b xs p g ∧ tr.guess =
        vote (returned (D.rootOutput x) t w j.val u (e+j.val) (g.net.materialize g.seen)) := by
  rw [← D.original]
  exact contest_derived k t w p r watch good j vote D Data.unchanged x

theorem contest_ideal (ideal : w j.val = false) :
    let tr := (D.derived f).game.run (contest a b xs p r watch j.val vote) k w (x,t)
    let us := a :: b :: xs
    let e := target p xs.length
    tr.guess = vote (t j.val) ∧ challengeCount tr.log = us.length ∧
      ∀ l < us.length, Screen.Accept k (e+l-1) tr ↔ 0 < k ∧ k ≤ r ∧ vote (t j.val) = true := by
  intro tr names e
  obtain ⟨reached, _, _, answer⟩ := contest_derived k t w p r watch good j vote D f x
  simp only [returned, ideal, Bool.false_eq_true, ite_false] at answer
  refine ⟨answer, reached.count, fun l lt ↦ ⟨fun ok ↦ ?_, fun ok ↦ ?_⟩⟩
  · obtain ⟨pos, le⟩ := (reached.predicate k).mp ok.1.1
    exact ⟨pos, le, answer.symm.trans ok.1.2⟩
  · have sub : e+l-1+1 = e+l := by unfold e target; omega
    obtain ⟨hc, hu⟩ := reached.event (item e lt)
    refine ⟨⟨(reached.predicate k).mpr ⟨ok.1, ok.2.1⟩, answer.trans ok.2.2⟩,
      ⟨names[l], counter a e names[l], ?_⟩, names[l], ?_⟩
    · rw [sub]; exact hc
    · rw [sub]; exact hu

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
