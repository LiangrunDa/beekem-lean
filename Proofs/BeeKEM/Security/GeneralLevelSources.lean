module

public import Proofs.BeeKEM.Security.GeneralLevelReplay

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s all : View} {c j d : Nat} {p : P.PK} {u : U} {τ : Tape P}

def Enrollment (N : Network U P) (ops : Nat → Action U P) (s : View) (p : P.PK) : Prop :=
  p = N.initial ∨ ∃ i ∈ s, ∃ a x, ops i = .add a x p

def PriorLevel (N : Network U P) (ops : Nat → Action U P) (s : View)
    (d : Nat) (p : P.PK) : Prop :=
  (d = 0 ∧ Enrollment N ops s p) ∨
    ∃ i ∈ s, ∃ x τ, ops i = .update x τ ∧
      d ≤ (N.materialize (N.dag.past i)).depth ∧ p = τ.key d

theorem honest_levels (honest : N.Honest K ops s) :
    LevelLog N s (PriorLevel N ops s) :=
  LevelLog.of_honest honest (.inl ⟨rfl, .inl rfl⟩)
    (fun i hi a x _ eq ↦ .inl ⟨rfl, .inr ⟨i, hi, a, x, eq⟩⟩)
    (fun i hi a σ eq _ le ↦ .inr ⟨i, hi, a, σ, eq, le, rfl⟩)

theorem materialize_levels (honest : N.Honest K ops s) :
    Levels (PriorLevel N ops s) (N.materialize s) :=
  (honest_levels honest).materialize (Finset.Subset.refl _)

theorem resolved_level (honest : N.Honest K ops s)
    (lt : j < (N.materialize s).depth)
    (peer : p ∈ (siblingAt (N.materialize s) u j).resolve) :
    ∃ d ≤ j, PriorLevel N ops s d p := by
  obtain ⟨good, eq⟩ := siblingAt_shape (materialize_fits N s).perfect u lt
  have src := ((materialize_levels honest).sibling u j).resolve good peer
  rwa [eq] at src

theorem peer_level (honest : N.Honest K ops s)
    (lt : j < (N.materialize s).depth)
    (peer : p ∈ layerPeers (N.materialize s) u τ j) :
    p = τ.dummy (j + 1) ∨ ∃ d ≤ j, PriorLevel N ops s d p :=
  (materialize_levels honest).peers (materialize_fits _ _).perfect lt peer

def SenderHeight (N : Network U P) (ops : Nat → Action U P) (s : View) : Prop :=
  ∀ i ∈ s, ∀ x σ, ops i = .update x σ →
    (N.materialize s).depth ≤ (N.materialize (N.dag.past i)).depth

def NonrootSource (N : Network U P) (ops : Nat → Action U P) (s : View)
    (j : Nat) (p : P.PK) : Prop :=
  Enrollment N ops s p ∨
    ∃ i ∈ s, ∃ x σ, ops i = .update x σ ∧
      ∃ d ≤ j, d < (N.materialize (N.dag.past i)).depth ∧ p = σ.key d

theorem PriorLevel.nonroot (src : PriorLevel N ops s d p) (height : SenderHeight N ops s)
    (le : d ≤ j) (lt : j < (N.materialize s).depth) : NonrootSource N ops s j p := by
  rcases src with ⟨_, enroll⟩ | ⟨i, hi, x, σ, eq, _, key⟩
  · exact .inl enroll
  · exact .inr ⟨i, hi, x, σ, eq, d, le,
      lt_of_le_of_lt le (lt.trans_le (height i hi x σ eq)), key⟩

theorem resolved_nonroot (honest : N.Honest K ops s) (height : SenderHeight N ops s)
    (lt : j < (N.materialize s).depth)
    (peer : p ∈ (siblingAt (N.materialize s) u j).resolve) :
    NonrootSource N ops s j p := by
  obtain ⟨_, le, src⟩ := resolved_level honest lt peer
  exact src.nonroot height le lt

theorem peer_nonroot (honest : N.Honest K ops s) (height : SenderHeight N ops s)
    (lt : j < (N.materialize s).depth)
    (peer : p ∈ layerPeers (N.materialize s) u τ j) :
    p = τ.dummy (j + 1) ∨ NonrootSource N ops s j p := by
  rcases peer_level honest lt peer with spare | ⟨_, le, src⟩
  · exact .inl spare
  · exact .inr (src.nonroot height le lt)

theorem peer_fixed_height {h : Nat} (closed : N.dag.Closed all)
    (honest : N.Honest K ops all)
    (fixed : ∀ i ∈ all, ∀ x σ, ops i = .update x σ →
      (N.materialize (N.dag.past i)).depth = h)
    (hi : c ∈ all) (up : ops c = .update u τ) (lt : j < h)
    (peer : p ∈ layerPeers (N.materialize (N.dag.past c)) u τ j) :
    p = τ.dummy (j + 1) ∨ Enrollment N ops (N.dag.past c) p ∨
      ∃ i ∈ N.dag.past c, i < c ∧ ∃ x σ, ops i = .update x σ ∧
        ∃ d ≤ j, d < h ∧ p = σ.key d := by
  have sub := closed c hi
  have curr := fixed c hi u τ up
  have height : SenderHeight N ops (N.dag.past c) := by
    intro i hp x σ eq
    rw [curr, fixed i (sub hp) x σ eq]
  rcases peer_nonroot (fun i hp ↦ honest i (sub hp)) height (lt.trans_eq curr.symm) peer with
    spare | init | ⟨i, hp, x, σ, eq, d, le, _, key⟩
  · exact .inl spare
  · exact .inr (.inl init)
  · exact .inr (.inr ⟨i, hp, N.dag.ranked hp, x, σ, eq, d, le, le.trans_lt lt, key⟩)

end Proofs.BeeKEM.Security
