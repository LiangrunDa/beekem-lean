module

public import Proofs.BeeKEM.Security.LiveAdaptiveFree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Free

variable {n h : Nat} [DecidableEq U] (I : Public.Inputs U P)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (s : Rules U P n h) (c : U → Nat) (tree : Tree U P)

def allOpen (g : Public.Group U P) (e : Nat) (hs : List (Response U P n)) :
    List U → Prop
  | [] => True
  | u :: us =>
    let ack : Response U P n := .inl (.published (c u) (Round.entry I g u))
    s.read u (c u) (hs ++ [ack]) = false ∧
      allOpen (Round.post I g u) (e+1) (hs ++ [ack, .inr (some (out ⟨u,e,tree⟩))]) us

theorem open_iff (g : Public.Group U P) (e j : Nat)
    (hs : List (Response U P n)) (members : List U) :
    challengeCount (window I out t w s.compile.lock s.compile.read c tree g e j hs members).1 = 0 ↔
      allOpen I out s c tree g e hs members := by
  induction members generalizing g e j hs with
  | nil => exact iff_of_true rfl trivial
  | cons u us ih =>
    let ack : Response U P n := .inl (.published (c u) (Round.entry I g u))
    have yes (qs : List (Query U)) : challengeCount (.update u e :: .challenge u (c u) e :: qs) =
        challengeCount qs + 1 := by
      simp [challengeCount, List.countP_cons, Query.isChallenge]
    have no (qs : List (Query U)) : challengeCount (.update u e :: .reveal u (c u) :: qs) =
        challengeCount qs := by
      simp [challengeCount, Query.isChallenge]
    cases act : s.read u (c u) (hs ++ [ack]) <;> unfold ack at act <;>
      simp only [window, Rules.compile, Bool.false_or, act, Bool.false_eq_true, ↓reduceIte,
        yes, no, allOpen, true_and, Bool.true_eq_false, false_and, Nat.add_one_ne_zero]
    exact ih _ _ _ _

theorem open_answers (g : Public.Group U P) (e j j' : Nat)
    (hs : List (Response U P n)) (members : List U) (ok : allOpen I out s c tree g e hs members) :
    (window I out t w s.compile.lock s.compile.read c tree g e j hs members).2 =
      answers I out t (fun _ ↦ true) c tree g e j' members := by
  induction members generalizing g e j j' hs with
  | nil => rfl
  | cons u us ih =>
    rw [allOpen] at ok
    simp only [window, Rules.compile, Bool.false_or, ok.1, Bool.false_eq_true, ↓reduceIte,
      answers, returned]
    refine congrArg (List.cons _) (congrArg (List.cons _) ?_)
    exact ih _ _ _ _ _ ok.2

theorem constant (g : Public.Group U P) (e : Nat) (hs : List (Response U P n))
    (members : List U) (no : ∀ u i ys, s.read u i ys = false) :
    allOpen I out s c tree g e hs members := by
  induction members generalizing g e hs with
  | nil => trivial
  | cons u us ih => exact ⟨no _ _ _, ih _ _ _⟩

variable {a b : U} {xs : List U} (k p : Nat) (watch : Watch)

def branch (a b : U) (xs : List U) (g : Public.Group U P) :=
  allOpen I out s (counter a (target p xs.length)) (g.net.materialize g.seen) g
    (target p xs.length) (start I k out t w a b xs p watch) (a :: b :: xs)

theorem report_open (g d : Public.Group U P) (good : (a :: b :: xs).Nodup) :
    challengeCount (report I k out t w a b xs p watch s.compile g d).log = 0 ↔
      branch I out t w s k p watch a b xs g := by
  have relay (members : List U) (c : U → Nat) (rows : List (U × Nat)) :
      challengeCount (relayLog members c rows) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
    exact Bool.false_ne_true
  have after (members : List U) (r e : Nat) : challengeCount (moveLog r e members) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, _, rfl⟩ := moves_only mem
    exact Bool.false_ne_true
  have leak (z : Public.Group U P) (members : List U) : challengeCount (exposeLog z members) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  have append (left right : List (Query U)) :
      challengeCount (left ++ right) = challengeCount left + challengeCount right := List.countP_append
  simp only [report, append, setup_count good, relay, after, leak, Nat.add_zero, Nat.zero_add]
  exact open_iff I out t w s _ _ _ _ _ _ _

end Free

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
