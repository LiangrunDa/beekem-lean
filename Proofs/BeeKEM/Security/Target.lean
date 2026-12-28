module

public import Proofs.BeeKEM.Security.Active
public import Proofs.BeeKEM.Security.RealLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret SingleChallenge

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {D : Controller U Ω S R P n} {k i j : Nat} {w : Nat → Bool}
  {ω : Coins Ω (Bits n)} {A : Game.Player U (Reply n R)}

def Retains (x y : Sample U P) : Prop :=
  ∀ e ∈ x.seen, e ∈ y.seen ∧ y.net.msg e = x.net.msg e

theorem Retains.refl (x : Sample U P) : Retains x x := fun _ hi ↦ ⟨hi, rfl⟩

theorem Retains.trans {x y z : Sample U P} (xy : Retains x y) (yz : Retains y z) :
    Retains x z := by
  intro e hi
  obtain ⟨hy, eq⟩ := xy e hi
  obtain ⟨hz, eq'⟩ := yz e hy
  exact ⟨hz, eq'.trans eq⟩

def AppendOnly (D : Controller U Ω S R P n) : Prop :=
  ∀ k ω s r, (∀ u j, r ≠ .challenge u j) → (∀ u j, r ≠ .reveal u j) →
    Retains (D.sample s) (D.sample (D.step k ω s r).state)

theorem AppendOnly.call (h : D.AppendOnly) (k : Nat) (ω : Coins Ω (Bits n))
    (st : State U S × Nat) (r : Request U) (v : Option Bool) :
    Retains (D.sample st.1.1) (D.sample (D.source.game.call k ω st r v).state.1.1) := by
  cases r with
  | challenge u j => rcases v with _ | (_ | _) <;> exact Retains.refl _
  | reveal u j => rcases v with _ | (_ | _) <;> exact Retains.refl _
  | _ =>
    rcases v with _ | (_ | _) <;>
      exact h k ω.1 st.1.1 _ (by simp) (by simp)

theorem AppendOnly.finish (h : D.AppendOnly) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (j : Nat) (s : State U S × Nat) (a : Strategy U (Reply n R)) :
    Retains (D.sample s.1.1) (D.sample (D.source.game.finish k ω w j s a).1.1) := by
  induction a generalizing j s with
  | stop => exact Retains.refl _
  | ask r next ih =>
    dsimp only [Game.finish]
    exact (h.call k ω s r _).trans (ih _ _ _)

theorem answers_update {s : State U S} {r : Request U} (yes : D.answers s r = true)
    (k : Nat) (ω : Coins Ω (Bits n)) (j : Nat) (b : Bool) :
    let a := D.transition k ω s j r b
    let x := D.sample s.1
    ∃ u c e patch ds, r.record a = .challenge u c e ∧ e ∈ x.seen ∧
      x.net.msg e = .update u patch ds := by
  cases r with
  | challenge u c =>
    obtain ⟨_, secret⟩ := Option.isSome_iff_exists.mp
      (show (D.read s u c).isSome = true from yes)
    obtain ⟨_, e, τ, idx, present, up, _⟩ := read_iff.mp secret
    let x := D.sample s.1
    let t := x.net.materialize (x.net.dag.past e)
    refine ⟨u, c, e, (t.plan x.keys u τ).path, t.direct u, ?_, present, ?_⟩
    · cases b <;> change Query.challenge u c ((D.index s.1 u c).getD 0) = _ <;> simp [idx]
    · rw [(x.honest e present).2, up]
      rfl
  | _ => contradiction

theorem AppendOnly.locate (h : D.AppendOnly) {s : State U S} {a : Strategy U (Reply n R)}
    (lo : j ≤ i) (active : D.activeFrom k ω w i j s a = true) :
    let t := D.source.game.execute k ω w j (s, j) a
    let x := D.sample (D.source.game.finish k ω w j (s, j) a).1.1
    ∃ u c e patch ds, target (i-j) t = some (.challenge u c e) ∧ e ∈ x.seen ∧
      x.net.msg e = .update u patch ds := by
  induction a generalizing j s with
  | stop => contradiction
  | ask r next ih =>
    let bit := if r.cost = 0 then none else some (w j)
    let ans := D.source.game.call k ω (s, j) r bit
    let more := next ans.reply
    have adv : ans.state.2 = j + r.cost := D.source.advance _ _ _ _ _
    have eta : (ans.state.1, j + r.cost) = ans.state := by rw [← adv]
    rw [activeFrom] at active
    dsimp only [Game.execute, Game.finish]
    by_cases later : j + r.cost ≤ i
    · rw [ite_eq_left later] at active
      rw [target_later _ _ _ later]
      have step := ih ans.reply (s := ans.state.1) later active
      rw [eta] at step
      exact step
    · rw [ite_eq_right later] at active
      have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      have isCh : r.cost ≠ 0 := by omega
      rw [show i - j = 0 by omega, target_now _ _ _ isCh]
      obtain ⟨u, c, e, patch, ds, hit, present, up⟩ := answers_update active k ω j (w j)
      have later := (h.call k ω (s, j) r bit).trans
        (h.finish k ω w (j + r.cost) ans.state more)
      obtain ⟨mem, same⟩ := later e present
      exact ⟨u, c, e, patch, ds, congrArg some hit, mem, same.trans up⟩

theorem challenged (pub : D.Publishes) (keep : D.AppendOnly) (yes : D.active A k w i ω = true) :
    let t := D.source.game.run A k w ω
    let x := D.final A k w ω
    ∃ e patch, Challenged t i x.net x.keys x.ops x.seen e patch := by
  let x := D.final A k w ω
  let start := D.source.game.init k ω
  have hit := keep.locate (s := start.1.1) (a := A start.2) (Nat.zero_le i) yes
  rw [Nat.sub_zero] at hit
  obtain ⟨u, c, e, patch, ds, q, present, up⟩ := hit
  exact ⟨e, patch, D.final_graph _ _ _ _, x.closed, x.honest,
    (pub.recorded A k w ω).1, present, ⟨u, c, q⟩, ⟨u, ds, up⟩⟩

end Proofs.BeeKEM.Security.Controller
