module

public import Proofs.BeeKEM.Security.Publication
public import Proofs.BeeKEM.Security.Programs

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret SingleChallenge MeasureTheory

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {D : Controller U Ω S R P n} {k i j : Nat} {w v : Nat → Bool}
  {ω : Coins Ω (Bits n)} {A : Game.Player U (Reply n R)}

def answers (D : Controller U Ω S R P n) (s : State U S) : Request U → Bool
  | .challenge u ctr => (D.read s u ctr).isSome
  | _ => false

def activeFrom (D : Controller U Ω S R P n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (i j : Nat) (s : State U S) : Strategy U (Reply n R) → Bool
  | .stop _ => false
  | .ask r next =>
    if j + r.cost ≤ i then
      let a := D.transition k ω s j r (w j)
      D.activeFrom k ω w i (j+r.cost) a.state.1 (next a.reply)
    else D.answers s r

def active (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R))
    (k : Nat) (w : Nat → Bool) (i : Nat) (ω : Coins Ω (Bits n)) : Bool :=
  let start := D.source.game.init k ω
  D.activeFrom k ω w i 0 start.1.1 (A start.2)

theorem transition_cursor (D : Controller U Ω S R P n) (k : Nat) (ω : Coins Ω (Bits n))
    (s : State U S) (j : Nat) (r : Request U) (b : Bool) :
    (D.transition k ω s j r b).state.2 = j + r.cost := D.source.advance _ _ _ _ _

theorem transition_inert (D : Controller U Ω S R P n) (k : Nat) (ω : Coins Ω (Bits n))
    (s : State U S) (j : Nat) {r : Request U} (no : D.answers s r = false) (b b' : Bool) :
    D.transition k ω s j r b = D.transition k ω s j r b' := by
  cases r with
  | challenge u ctr =>
    have none : D.read s u ctr = none := by simpa [answers] using no
    cases b <;> cases b' <;>
      simp [transition, Request.cost, source, Source.game, Source.offer, Source.prepare, Offer.pick,
        Offer.fake, fetch, none]
  | _ => rfl

theorem replay_inactive {s : State U S} {a : Strategy U (Reply n R)} (lo : j ≤ i)
    (inactive : D.activeFrom k ω w i j s a = false) (same : ∀ l, l ≠ i → w l = v l) :
    D.source.game.execute k ω w j (s, j) a = D.source.game.execute k ω v j (s, j) a := by
  induction a generalizing j s with
  | stop => rfl
  | ask r next ih =>
    rw [activeFrom] at inactive
    let ans := D.transition k ω s j r (w j)
    have adv : ans.state.2 = j + r.cost := D.transition_cursor _ _ _ _ _ _
    have now : D.transition k ω s j r (v j) = ans := by
      by_cases later : j + r.cost ≤ i
      · by_cases zero : r.cost = 0
        · simp only [ans, transition, zero, ite_true]
        · rw [← same j (by omega)]
      · rw [ite_eq_right later] at inactive
        exact D.transition_inert k ω s j inactive _ _
    have rest : D.source.game.execute k ω w (j + r.cost) ans.state (next ans.reply) =
        D.source.game.execute k ω v (j + r.cost) ans.state (next ans.reply) := by
      by_cases later : j + r.cost ≤ i
      · rw [ite_eq_left later] at inactive
        have e : (ans.state.1, j + r.cost) = ans.state := by rw [← adv]
        exact e ▸ ih _ later inactive
      · apply Game.execute_congr
        intro l low _
        exact same l (by omega)
    dsimp only [Game.execute]
    unfold transition at now
    rw [now]
    exact congrArg (fun t : Transcript U ↦ t.record r ans) rest

theorem inactive_eq (h : D.active A k w i ω = false) (same : ∀ l, l ≠ i → w l = v l) :
    D.source.game.run A k w ω = D.source.game.run A k v ω :=
  replay_inactive (Nat.zero_le _) h same

theorem ki_all_rejected [MeasurableSpace Ω] (μ : Measure (Coins Ω (Bits n))) {c l : Nat}
    (budget : D.source.game.Budget A c l) (hk : 1 ≤ k)
    (rejected : ∀ i < c, ∀ ω, D.active A k (world c i true) i ω = false) :
    D.source.game.ki μ A k = 0 := by
  have each (i : Nat) (hi : i < c) :
      Batch.event D.source.game A c k i true = Batch.event D.source.game A c k i false := by
    ext ω
    have change := inactive_eq (v := world c i false) (rejected i hi ω)
      (fun j ne ↦ by simp [world, ne])
    simp only [Batch.event, Set.mem_ofPred_eq, change]
  obtain ⟨j, hj, le⟩ := Hybrid.many_to_single
    (Game.cut_limited (G := D.source.game) (μ := μ) (A := A) (c := c) (κ := k))
  rw [Game.cut_constant budget hk, Game.cut_constant budget hk false] at le
  refine le_antisymm (le.trans_eq ?_) Game.ki_nonneg
  by_cases hc : 0 < c
  · rw [Hybrid.gap, ← Batch.event_eq, ← Batch.event_eq, each j (hj hc)]
    simp
  · simp [Nat.eq_zero_of_not_pos hc]

theorem presents_of_active {W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] {c : Nat} {r : Batch.Rows P W}
    {μ : Measure (Coins Ω (Bits n))} {ν : ∀ d, Measure (Batch.Tape P W d)}
    (skip : ∀ i < c, r i = none → ∀ᵐ ω ∂μ, D.active A k (world c i true) i ω = false)
    (layer : ∀ i < c, ∀ d, r i = some d → d.Presents μ ν
      (Batch.event D.source.game A c k i true) (Batch.event D.source.game A c k i false)) :
    Batch.Presents r D.source.game μ ν A c k := by
  intro i hi
  cases e : r i with
  | some d => exact layer i hi d e
  | none =>
    apply (skip i hi e).mono
    intro ω rejected
    have h := inactive_eq (v := world c i false) rejected (fun j ne ↦ by simp [world, ne])
    simp only [Batch.event, Set.mem_ofPred_eq, h]

end Proofs.BeeKEM.Security.Controller
