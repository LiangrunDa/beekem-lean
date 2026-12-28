module

public import Proofs.BeeKEM.Security.GeneralCutLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n c k : Nat} {qs : List (Query U)}

def Window (qs : List (Query U)) (k c : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → ∃ r ≥ c,
    (∀ a i j, i ∈ s → j ∈ s → Query.add a x i ∈ qs → Query.update x j ∈ qs → r < j → i < j) ∧
    ((r = c ∧ c ∈ s) ∨ k ≤ ((Security.rotations qs s x).filter (r < ·)).card)

theorem CutLog.window (ok : CutLog qs c) : Window qs k c := by
  intro x s leak
  obtain ⟨seen, order⟩ := ok x s leak
  exact ⟨c, le_rfl, order, .inl ⟨rfl, seen⟩⟩

theorem Window.zero (qs : List (Query U)) (c : Nat) : Window qs 0 c := by
  intro x s _
  refine ⟨max c (s.sup id), le_max_left _ _, ?_, .inr (Nat.zero_le _)⟩
  intro a i j hi _ _ _ late
  exact ((show i ≤ s.sup id from Finset.le_sup (f := id) hi).trans (le_max_right _ _)).trans_lt late

theorem Window.of_count (many : ∀ x s, Query.compromise x s ∈ qs →
    ∃ r ≥ c, (∀ a i, Query.add a x i ∈ qs → i ∈ s → i ≤ r) ∧
      k ≤ ((Security.rotations qs s x).filter (r < ·)).card) : Window qs k c := by
  intro x s leak
  obtain ⟨r, le, extras, enough⟩ := many x s leak
  exact ⟨r, le, fun a i _ hi _ add _ late ↦ (extras a i add hi).trans_lt late, .inr enough⟩

variable [DecidableEq U] {a x : U} {ctr : Nat} {z : Snapshot U P} {p : P.PK}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

theorem window_local
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (up : IsUpdate (D.controller.source.game.run A k w ω).log c)
    (ok : Window (D.controller.source.game.run A k w ω).log k c)
    (answer : (x, z) ∈ snapshots D k ω w A) :
    let y := D.controller.final A k w ω
    ∃ r ≥ c, EarlierAdds y.net z.seen x r ∧ AfterCut y.net z.seen x k r := by
  let y := D.controller.final A k w ω
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have sub := ((recorded D k ω w A).capture x z answer).subset
  obtain ⟨r, le, order, enough⟩ := ok x z.seen logged
  refine ⟨r, le, ?_, ?_⟩
  · intro i hi add j hj late rot
    have update := D.publishes.rotated A k ω w j (sub hj) x rot
    cases eq : y.net.msg i with
    | add b value =>
      change (y.net.msg i).Adds x at add
      rw [eq, Message.Adds] at add
      obtain rfl := add
      obtain ⟨u, query⟩ := (D.publishes.recorded A k w ω).1 i (sub hi) _ _ eq
      exact order u i j hi hj query update late
    | _ => change (y.net.msg i).Adds x at add; rw [eq] at add; contradiction
  · rcases enough with ⟨rfl, seen⟩ | many
    · exact cut_received D k ω w A safe challenge up answer seen le
    · apply AfterCut.of_count _ many
      intro i hi u
      have actual := rotations D k ω w A i (sub hi) u
      exact ⟨fun event ↦ actual.mp (operationLog.update.mpr ⟨event, sub hi⟩),
        fun rot ↦ (operationLog.update.mp (actual.mpr rot)).1⟩
theorem held_window
    (safe : let t := D.controller.source.game.run A k w ω
      BeePred t.dag k t.log)
    (challenge : Query.challenge a ctr c ∈ (D.controller.source.game.run A k w ω).log)
    (up : IsUpdate (D.controller.source.game.run A k w ω).log c)
    (ok : Window (D.controller.source.game.run A k w ω).log k c)
    (answer : (x, z) ∈ snapshots D k ω w A)
    (hp : p ∈ z.held.map Prod.fst) :
    let y := D.controller.final A k w ω
    ∃ i ∈ y.seen, c < i ∧ (y.net.msg i).Rotates x ∧ p = (D.tape ω.1 x i).key 0 := by
  obtain ⟨_, le, early, after⟩ := window_local D k ω w A safe challenge up ok answer
  obtain ⟨i, hi, late, rest⟩ := held_after_cut_local D k ω w A answer early after hp
  exact ⟨i, hi, le.trans_lt late, rest⟩

end Proofs.BeeKEM.Security.Live.Archive
