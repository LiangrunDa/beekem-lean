module

public import Proofs.BeeKEM.Security.GeneralLevelSources
public import Proofs.BeeKEM.Security.LiveTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Controller.Reply n (Reply U P))) {c j h : Nat}
  {u : U} {p : P.PK} {τ : Tape P}

theorem final_enrollment {s : View}
    (sub : s ⊆ (D.controller.final A k w ω).seen)
    (source : let y := D.controller.final A k w ω
      Enrollment y.net y.ops s p) :
    ∃ x, p = D.initial ω.1 x := by
  obtain ⟨_, init, supplied⟩ := D.final_sourced k ω w A
  rcases source with key | ⟨i, hi, a, x, add⟩
  · exact ⟨_, key.trans init⟩
  · have same := supplied i (sub hi)
    rw [add] at same
    exact ⟨x, same⟩

theorem final_peer (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (lt : let N := (D.controller.final A k w ω).net
      j < (N.materialize (N.dag.past c)).depth)
    (peer : let N := (D.controller.final A k w ω).net
      p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    let y := D.controller.final A k w ω
    p = (D.tape ω.1 u c).dummy (j + 1) ∨ (∃ x, p = D.initial ω.1 x) ∨
      ∃ i ∈ y.net.dag.past c, 0 < i ∧ i < c ∧ ∃ x,
        y.ops i = .update x (D.tape ω.1 x i) ∧
        ∃ d ≤ j, d ≤ (y.net.materialize (y.net.dag.past i)).depth ∧
          p = (D.tape ω.1 x i).key d := by
  let y := D.controller.final A k w ω
  have sub := y.closed c hi
  have honest : y.net.Honest y.keys y.ops (y.net.dag.past c) :=
    fun i hp ↦ y.honest i (sub hp)
  rcases peer_level honest lt peer with spare | ⟨d, le, init | ⟨i, hp, x, σ, eq, used, key⟩⟩
  · exact .inl (by rw [← D.final_tape k ω w A hi up]; exact spare)
  · exact .inr (.inl (D.final_enrollment k ω w A sub init.2))
  · obtain rfl := D.final_tape k ω w A (sub hp) eq
    exact .inr (.inr ⟨i, hp, (D.numbered.present _ i (sub hp)).1,
      y.net.dag.ranked hp, x, eq, d, le, used, key⟩)

theorem final_peer_nonroot (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (height : let y := D.controller.final A k w ω
      SenderHeight y.net y.ops (y.net.dag.past c))
    (lt : let N := (D.controller.final A k w ω).net
      j < (N.materialize (N.dag.past c)).depth)
    (peer : let N := (D.controller.final A k w ω).net
      p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    let y := D.controller.final A k w ω
    p = (D.tape ω.1 u c).dummy (j + 1) ∨ (∃ x, p = D.initial ω.1 x) ∨
      ∃ i ∈ y.net.dag.past c, 0 < i ∧ i < c ∧ ∃ x,
        y.ops i = .update x (D.tape ω.1 x i) ∧
        ∃ d ≤ j, d < (y.net.materialize (y.net.dag.past i)).depth ∧
          p = (D.tape ω.1 x i).key d := by
  rcases D.final_peer k ω w A hi up lt peer with spare | init |
      ⟨i, hp, pos, before, x, eq, d, le, _, key⟩
  · exact .inl spare
  · exact .inr (.inl init)
  · exact .inr (.inr ⟨i, hp, pos, before, x, eq, d, le,
      (le.trans_lt lt).trans_le (height i hp x _ eq), key⟩)

theorem final_peer_fixed (fixed : let y := D.controller.final A k w ω
      ∀ i ∈ y.seen, ∀ x σ, y.ops i = .update x σ →
        (y.net.materialize (y.net.dag.past i)).depth = h)
    (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ)
    (lt : j < h)
    (peer : let N := (D.controller.final A k w ω).net
      p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    let y := D.controller.final A k w ω
    p = (D.tape ω.1 u c).dummy (j + 1) ∨ (∃ x, p = D.initial ω.1 x) ∨
      ∃ i ∈ y.net.dag.past c, 0 < i ∧ i < c ∧ ∃ x,
        y.ops i = .update x (D.tape ω.1 x i) ∧
        ∃ d ≤ j, d < h ∧ p = (D.tape ω.1 x i).key d := by
  have depth := fixed c hi u τ up
  rcases D.final_peer k ω w A hi up (lt.trans_eq depth.symm) peer with spare | init |
      ⟨i, hp, pos, before, x, eq, d, le, _, key⟩
  · exact .inl spare
  · exact .inr (.inl init)
  · exact .inr (.inr ⟨i, hp, pos, before, x, eq, d, le, le.trans_lt lt, key⟩)

end Proofs.BeeKEM.Security.Live.Data
