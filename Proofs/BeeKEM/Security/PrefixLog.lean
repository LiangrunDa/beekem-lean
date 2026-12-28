module

public import Proofs.BeeKEM.Security.ActiveLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.IdealSecret

open SingleChallenge

variable {U Ω K S R : Type}

def history (i : Nat) : List (Query U) → List (Query U)
  | [] => []
  | q :: qs =>
    if q.isChallenge then
      if i = 0 then [] else q :: history (i-1) qs
    else q :: history i qs

theorem history_prefix (i : Nat) (log : List (Query U)) : (history i log).IsPrefix log := by
  induction log generalizing i with
  | nil => exact List.nil_prefix
  | cons q qs ih =>
    rw [history]
    split_ifs
    · exact List.nil_prefix
    · exact (List.prefix_cons_inj _).mpr (ih _)
    · exact (List.prefix_cons_inj _).mpr (ih _)

theorem history_cons_later {j i : Nat} (r : Request U) (a : Answer S R)
    (qs : List (Query U)) (le : j + r.cost ≤ i) :
    history (i-j) (r.record a :: qs) = r.record a :: history (i-(j+r.cost)) qs := by
  have flag : (r.record a).isChallenge = decide (r.cost ≠ 0) := by cases r <;> rfl
  rw [history, flag]
  by_cases zero : r.cost = 0
  · simp [zero]
  have one : r.cost = 1 := by cases r <;> simp_all [Request.cost]
  simp [zero, show i-j ≠ 0 by omega, show i-j-1 = i-(j+r.cost) by omega]

theorem history_cons_now (r : Request U) (a : Answer S R) (qs : List (Query U))
    (cost : r.cost ≠ 0) : history 0 (r.record a :: qs) = [] := by
  have flag : (r.record a).isChallenge = true := by
    cases r <;> simp_all [Request.cost, Request.record, Query.isChallenge]
  rw [history, ite_eq_left flag, ite_eq_left rfl]

theorem history_eq_self {i : Nat} {log : List (Query U)} (h : challengeCount log ≤ i) :
    history i log = log := by
  induction log generalizing i with
  | nil => rfl
  | cons q qs ih =>
    rw [history]
    simp only [challengeCount, List.countP_cons] at h
    split
    · rename_i yes
      rw [ite_eq_left yes] at h
      rw [ite_eq_right (show i ≠ 0 by omega), ih (by unfold challengeCount; omega)]
    · rw [ih (by unfold challengeCount; omega)]

theorem history_count (i : Nat) (log : List (Query U)) :
    challengeCount (history i log) = min i (challengeCount log) := by
  induction log generalizing i with
  | nil => simp [history]
  | cons q qs ih =>
    simp only [challengeCount] at ih
    rw [history]
    split
    · rename_i yes
      split
      · rename_i zero
        simp [zero]
      · simp only [challengeCount, List.countP_cons, yes, ite_true, ih]
        omega
    · rename_i no
      simp [challengeCount, no, ih]

theorem history_split {log : List (Query U)} {i : Nat} {q : Query U}
    (found : (log.filter Query.isChallenge)[i]? = some q) :
    ∃ rest, log = history i log ++ q :: rest := by
  induction log generalizing i with
  | nil => simp at found
  | cons p ps ih =>
    rw [List.filter_cons] at found
    rw [history]
    split
    · rename_i yes
      rw [ite_eq_left yes] at found
      cases i with
      | zero =>
        have e : p = q := Option.some.inj found
        exact ⟨ps, by simp [e]⟩
      | succ i =>
        obtain ⟨rest, h⟩ := ih (i := i) (by simpa using found)
        exact ⟨rest, by simpa using congrArg (List.cons p) h⟩
    · rename_i no
      rw [ite_eq_right no] at found
      obtain ⟨rest, h⟩ := ih found
      exact ⟨rest, congrArg (List.cons p) h⟩

theorem record_pick (r : Request U) (a : Offer S R) (b : Option Bool) :
    r.record (a.pick b) = r.record a.real := by
  rcases b with _ | (_ | _) <;> cases r <;> rfl

theorem execute_history (D : Source U Ω S R K) (k i : Nat) (st : S × Nat)
    (a : Strategy U R) {x y : Coins Ω K} {w v : Nat → Bool} (past : Before i x y)
    (same : ∀ j < i, w j = v j) (bound : st.2 ≤ i) :
    history (i-st.2) (D.game.execute k x w st.2 st a).log =
      history (i-st.2) (D.game.execute k y v st.2 st a).log ∧
    target (i-st.2) (D.game.execute k x w st.2 st a) =
      target (i-st.2) (D.game.execute k y v st.2 st a) := by
  induction a generalizing st with
  | stop => exact ⟨rfl, rfl⟩
  | ask r next ih =>
    dsimp only [Game.execute]
    by_cases later : st.2 + r.cost ≤ i
    · have bits : (if r.cost = 0 then none else some (w st.2)) =
          (if r.cost = 0 then none else some (v st.2)) := by
        split
        · rfl
        · rw [same st.2 (by omega)]
      let bit := if r.cost = 0 then none else some (v st.2)
      let ans := D.game.call k y st r bit
      have adv : ans.state.2 = st.2 + r.cost := D.advance _ _ _ _ _
      have tail := ih ans.reply ans.state (adv.trans_le later)
      rw [adv] at tail
      rw [bits, call_before D _ _ _ _ past later]
      constructor
      · dsimp only [Transcript.record]
        rw [history_cons_later _ _ _ later, history_cons_later _ _ _ later]
        exact congrArg (List.cons (r.record ans)) tail.1
      · rw [target_later _ _ _ later, target_later _ _ _ later]
        exact tail.2
    · have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      have cost : r.cost ≠ 0 := by omega
      rw [show i - st.2 = 0 by omega]
      constructor
      · dsimp only [Transcript.record]
        rw [history_cons_now _ _ _ cost, history_cons_now _ _ _ cost]
      · rw [target_now _ _ _ cost, target_now _ _ _ cost, log_entry D _ _ _ _ past.1]
        exact congrArg some ((record_pick r (D.offer k y st r) _).trans (record_pick _ _ _).symm)

theorem history_past (D : Source U Ω S R K) (A : Game.Player U R) (k i : Nat)
    {x y : Coins Ω K} {w v : Nat → Bool} (past : Before i x y) (same : ∀ j < i, w j = v j) :
    history i (D.game.run A k w x).log = history i (D.game.run A k v y).log ∧
      target i (D.game.run A k w x) = target i (D.game.run A k v y) := by
  let start := D.init k y.1
  have eq := execute_history D k i (start.1, 0) (A start.2) past same (Nat.zero_le _)
  simpa only [Game.run, Source.game, past.1, Nat.sub_zero, start] using eq

end Proofs.BeeKEM.Security.IdealSecret
