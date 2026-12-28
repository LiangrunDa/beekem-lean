module

public import Proofs.BeeKEM.Security.PhaseForget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

variable {U : Type}

def windowEntry (lo hi j : Nat) : Query U → Query U
  | .challenge a c i => if lo ≤ j ∧ j < hi then .challenge a c i else .reveal a c
  | r => r

def windowFrom (lo hi : Nat) : Nat → List (Query U) → List (Query U)
  | _, [] => []
  | j, r :: qs => windowEntry lo hi j r ::
      windowFrom lo hi (j + (if r.isChallenge then 1 else 0)) qs

def window (lo hi : Nat) (qs : List (Query U)) := windowFrom lo hi 0 qs

theorem windowFrom_cons (lo hi j : Nat) (r : Query U) (qs : List (Query U)) :
    windowFrom lo hi j (r :: qs) =
      windowEntry lo hi j r :: windowFrom lo hi (j + (if r.isChallenge then 1 else 0)) qs :=
  rfl

@[simp] theorem windowFrom_nil (lo hi j : Nat) :
    windowFrom lo hi j ([] : List (Query U)) = [] := rfl

theorem windowEntry_weakens (lo hi j : Nat) (r : Query U) :
    Weakens r (windowEntry lo hi j r) := by
  cases r with
  | challenge =>
    rw [windowEntry]
    split
    · exact .same _
    · exact .hide _ _ _
  | _ => exact .same _

theorem windowFrom_weakens (lo hi j : Nat) (qs : List (Query U)) :
    List.Forall₂ Weakens qs (windowFrom lo hi j qs) := by
  induction qs generalizing j with
  | nil => exact .nil
  | cons r _ ih => exact .cons (windowEntry_weakens lo hi j r) (ih _)

theorem window_weakens (lo hi : Nat) (qs : List (Query U)) :
    List.Forall₂ Weakens qs (window lo hi qs) := windowFrom_weakens lo hi 0 qs

theorem window_safe (lo hi : Nat) {g : DAG} {k : Nat} {qs : List (Query U)}
    (ok : BeePred g k qs) : BeePred g k (window lo hi qs) :=
  weaken (window_weakens lo hi qs) ok

theorem challengeCount_cons (r : Query U) (qs : List (Query U)) :
    challengeCount (r :: qs) = (if r.isChallenge then 1 else 0) + challengeCount qs := by
  simp [challengeCount, List.countP_cons, Nat.add_comm]

theorem windowFrom_append (lo hi j : Nat) (xs ys : List (Query U)) :
    windowFrom lo hi j (xs ++ ys) =
      windowFrom lo hi j xs ++ windowFrom lo hi (j + challengeCount xs) ys := by
  induction xs generalizing j with
  | nil => simp
  | cons r _ ih => simp only [List.cons_append, windowFrom_cons, challengeCount_cons, ih, Nat.add_assoc]

theorem windowEntry_challenge (lo hi j : Nat) (r : Query U) :
    (windowEntry lo hi j r).isChallenge =
      if lo ≤ j ∧ j < hi then r.isChallenge else false := by
  by_cases h : lo ≤ j ∧ j < hi <;> cases r <;> simp [windowEntry, h, Query.isChallenge]

theorem windowFrom_count_exact (lo hi j : Nat) (qs : List (Query U)) :
    challengeCount (windowFrom lo hi j qs) = min hi (j + challengeCount qs) - max lo j := by
  induction qs generalizing j with
  | nil => simp only [windowFrom_nil,challengeCount_nil]; omega
  | cons r qs ih =>
    rw [windowFrom_cons, challengeCount_cons, windowEntry_challenge, challengeCount_cons, ih]
    cases r.isChallenge <;> by_cases range : lo ≤ j ∧ j < hi <;>
      simp only [range, and_self, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem window_count_exact (lo hi : Nat) (qs : List (Query U)) :
    challengeCount (window lo hi qs) = min hi (challengeCount qs) - lo := by
  simp only [window, windowFrom_count_exact, Nat.zero_add, Nat.max_zero]

theorem window_count (lo hi : Nat) (qs : List (Query U)) :
    challengeCount (window lo hi qs) ≤ hi - lo := by
  rw [window_count_exact]
  omega

end Proofs.BeeKEM.Security.Live.Phase
