module

public import Proofs.BeeKEM.Security.OneSession
public import Proofs.BeeKEM.Security.ActiveLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open SingleChallenge IdealSecret
open SessionExample (Phase seen graph)
open Controller (State)

variable {Ω : Type} {P : Suite} {n : Nat}

abbrev Response (P : Suite) (n : Nat) := Controller.Reply n (Reply P)
abbrev Player (P : Suite) (n : Nat) := Game.Player Unit (Response P n)

def takes (s : Phase) : Request Unit → Bool
  | .challenge _ c | .reveal _ c => decide (s = .updated ∧ c = 2)
  | _ => false

def publicStep (v : Version P) (s : Phase) (y : Option (Bits n)) :
    Request Unit → Answer Phase (Response P n)
  | .challenge u c | .reveal u c => ⟨s, .inr y, (index s u c).getD 0, seen s, false⟩
  | r =>
    let a := stepPublic v s r
    ⟨a.state, .inl a.reply, a.op, a.seen, a.autoWin⟩

def localState (x : Ω) (s : Phase) (used : Bool) : State Unit (Ω × Phase) :=
  ((x, s), if used then {((), 2)} else ∅)

def attach (x : Ω) (j : Nat) (used : Bool) (a : Answer Phase (Response P n)) :
    Answer (State Unit (Ω × Phase) × Nat) (Response P n) :=
  ⟨(localState x a.state used, j), a.reply, a.op, a.seen, a.autoWin⟩

theorem record_attach (x : Ω) (j : Nat) (u : Bool) (a : Answer Phase (Response P n))
    (r : Request Unit) : r.record (attach x j u a) = r.record a := by
  cases r <;> rfl

namespace Data

variable (D : Data Ω P n)

theorem read (x : Ω) (s : Phase) (u : Bool) (c : Nat) :
    D.controller.read (localState x s u) () c =
      if !u && decide (s = .updated ∧ c = 2) then some (D.secret x) else none := by
  cases u <;> by_cases hc : c = 2 <;> simp [Controller.read, localState, D.lookup, hc]

theorem fetch (x : Ω) (s : Phase) (u : Bool) (c : Nat) :
    D.controller.fetch (localState x s u) () c =
      let a := decide (s = .updated ∧ c = 2)
      ⟨localState x s (u || a), if !u && a then some (D.secret x) else none,
        (index s () c).getD 0, seen s, false⟩ := by
  rw [Controller.fetch, D.read]
  change Answer.mk ((x,s), _) _ ((D.controller.index (x,s) () c).getD 0) (seen s) false = _
  by_cases h : s = .updated ∧ c = 2
  · obtain ⟨rfl, rfl⟩ := h
    cases u <;> simp [localState, D.index_eq]
  · cases u <;> simp [h, localState, D.index_eq]

theorem answers (x : Ω) (s : Phase) (u : Bool) (r : Request Unit) :
    D.controller.answers (localState x s u) r =
      (!u && takes s r && decide (r.cost ≠ 0)) := by
  cases r with
  | challenge a c =>
    cases a
    cases u <;> by_cases h : s = .updated ∧ c = 2 <;>
      simp only [Controller.answers, D.read, takes, Request.cost, h, decide_false]
    all_goals simp
  | _ => simp [Controller.answers, takes, Request.cost]

theorem simulate_step (k : Nat) (ω : Coins Ω (Bits n)) (s : Phase) (u : Bool)
    (j : Nat) (r : Request Unit) (b : Bool) :
    D.controller.transition k ω (localState ω.1 s u) j r b =
      attach ω.1 (j + r.cost) (u || takes s r)
        (publicStep (D.version ω.1) s
          (if !u && takes s r then
            some (if r.cost = 0 ∨ b = true then D.secret ω.1 else ω.2 j) else none) r) := by
  cases r with
  | challenge a c =>
    cases a
    cases b <;> simp only [Controller.transition, Request.cost, Nat.one_ne_zero, ite_false,
      Controller.source, Source.game, Source.offer, Source.prepare, Offer.pick, Offer.fake,
      D.fetch, attach, publicStep, takes]
    all_goals split <;> simp_all
  | reveal a c =>
    cases a
    simp only [Controller.transition, Request.cost, ite_true,
      Controller.source, Source.game, Source.offer, Source.prepare, Controller.ordinary,
      Offer.pick, D.fetch, attach, publicStep, takes]
    simp
  | _ => cases u <;> rfl

theorem spent (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i j : Nat)
    (s : Phase) (a : Strategy Unit (Response P n)) :
    D.controller.activeFrom k ω w i j (localState ω.1 s true) a = false := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [Controller.activeFrom]
    split
    · rw [D.simulate_step]
      exact ih _ _ _
    · rw [D.answers]
      rfl

end Data

def replay (v : Version P) (y : Bits n) (i j : Nat) (s : Phase) :
    Strategy Unit (Response P n) → Option (Transcript Unit)
  | .stop b => if i < j then some ⟨graph, [], b, false⟩ else none
  | .ask r next =>
    if i < j ∨ takes s r = decide (i < j + r.cost) then
      let a := publicStep v s (if j = i ∧ r.cost ≠ 0 then some y else none) r
      (replay v y i (j+r.cost) a.state (next a.reply)).map (fun t ↦ t.record r a)
    else none

namespace Data

variable (D : Data Ω P n)

theorem allowed_step (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i j : Nat)
    (s : Phase) (r : Request Unit)
    (allowed : i < j ∨ takes s r = decide (i < j + r.cost)) :
    let y := if w i then D.secret ω.1 else ω.2 i
    let a := publicStep (D.version ω.1) s (if j = i ∧ r.cost ≠ 0 then some y else none) r
    D.controller.transition k ω (localState ω.1 s (decide (i < j))) j r (w j) =
      attach ω.1 (j+r.cost) (decide (i < j + r.cost)) a := by
  rw [D.simulate_step]
  have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
  by_cases old : i < j
  · simp [old, show i < j + r.cost by omega, old.ne']
  have taken := allowed.resolve_left old
  by_cases now : i < j + r.cost
  · have eq : j = i := by omega
    have ne : r.cost ≠ 0 := by omega
    simp [taken, ne, Nat.pos_of_ne_zero ne, eq]
  · have no : ¬ (j = i ∧ r.cost ≠ 0) := by omega
    simp [old, taken, now, no]

theorem denied_step (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i j : Nat)
    (s : Phase) (r : Request Unit) (next : Response P n → Strategy Unit (Response P n))
    (denied : ¬ (i < j ∨ takes s r = decide (i < j + r.cost))) :
    D.controller.activeFrom k ω w i j (localState ω.1 s (decide (i < j))) (.ask r next) =
      false := by
  push Not at denied
  obtain ⟨old, ne⟩ := denied
  rw [Controller.activeFrom]
  split
  next later =>
    have taken : takes s r = true := by simpa [Nat.not_lt.mpr later] using ne
    rw [D.simulate_step, taken, Bool.or_true]
    exact D.spent k ω w i _ _ _
  next later =>
    have missed : takes s r = false := by simpa [Nat.lt_of_not_ge later] using ne
    simp [D.answers, missed]

def masked (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i j : Nat)
    (s : Phase) (a : Strategy Unit (Response P n)) : Option (Transcript Unit) :=
  let st := localState ω.1 s (decide (i < j))
  if i < j ∨ D.controller.activeFrom k ω w i j st a = true then
    some (D.controller.source.game.execute k ω w j (st, j) a)
  else none

theorem replay_eq (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (i j : Nat)
    (s : Phase) (a : Strategy Unit (Response P n)) :
    replay (D.version ω.1) (if w i then D.secret ω.1 else ω.2 i) i j s a =
      D.masked k ω w i j s a := by
  induction a generalizing j s with
  | stop b =>
    by_cases lt : i < j <;> simp only [replay, masked, Controller.activeFrom, lt,
      Bool.false_eq_true, or_false, ite_true, ite_false]
    rfl
  | ask r next ih =>
    rw [replay, masked]
    by_cases allowed : i < j ∨ takes s r = decide (i < j + r.cost)
    · let y := if w i then D.secret ω.1 else ω.2 i
      let a := publicStep (D.version ω.1) s (if j = i ∧ r.cost ≠ 0 then some y else none) r
      let st := localState ω.1 s (decide (i < j))
      let st' := localState ω.1 a.state (decide (i < j+r.cost))
      have step : D.controller.transition k ω st j r (w j) =
          attach ω.1 (j+r.cost) (decide (i < j+r.cost)) a := D.allowed_step k ω w i j s r allowed
      have guard : (i < j ∨ D.controller.activeFrom k ω w i j st (.ask r next) = true) ↔
          (i < j+r.cost ∨ D.controller.activeFrom k ω w i (j+r.cost) st' (next a.reply) = true) := by
        rw [Controller.activeFrom, step]
        by_cases later : j+r.cost ≤ i
        · rw [ite_eq_left later, or_iff_right (show ¬ i < j by omega), or_iff_right (Nat.not_lt.mpr later)]
          rfl
        · have lt := Nat.lt_of_not_ge later
          refine iff_of_true ?_ (.inl lt)
          rw [ite_eq_right later]
          by_cases old : i < j
          · exact .inl old
          · have taken : takes s r = true := by simpa [lt] using allowed.resolve_left old
            exact .inr (by simp [st, D.answers, taken, old, show r.cost ≠ 0 by omega])
      rw [ite_eq_left allowed]
      dsimp only
      rw [ih, masked]
      dsimp only [Game.execute]
      unfold Controller.transition at step
      rw [step, ite_cond_congr (propext guard)]
      change Option.map (fun t : Transcript Unit ↦ t.record r a)
        (if i < j+r.cost ∨ D.controller.activeFrom k ω w i (j+r.cost) st' (next a.reply) = true
         then some (D.controller.source.game.execute k ω w (j+r.cost) (st', j+r.cost) (next a.reply))
         else none) = _
      split
      · simp only [Option.map_some, Transcript.record, record_attach]
        rfl
      · rfl
    · have deny := D.denied_step k ω w i j s r next allowed
      rw [ite_eq_right allowed]
      dsimp only
      have no : ¬ (i < j ∨ D.controller.activeFrom k ω w i j
          (localState ω.1 s (decide (i < j))) (.ask r next) = true) :=
        not_or.mpr ⟨(not_or.mp allowed).1, Bool.eq_false_iff.mp deny⟩
      rw [ite_eq_right no]

theorem replay_start (A : Player P n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (i : Nat) :
    replay (D.version ω.1) (if w i then D.secret ω.1 else ω.2 i) i 0 .ready
      (A (.inl (some (D.initial ω.1), none))) =
      if D.controller.active A k w i ω then some (D.controller.source.game.run A k w ω)
      else none := by
  rw [D.replay_eq k, masked]
  simp only [Nat.not_lt_zero, false_or]
  rfl

theorem run_graph (A : Player P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    (D.controller.source.game.run A k w ω).dag = graph := by
  rw [← D.controller.final_graph]
  rfl

end Data
end Proofs.BeeKEM.Security.OneSession
