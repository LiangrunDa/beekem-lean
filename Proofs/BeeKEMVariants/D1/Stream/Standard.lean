module

public import Proofs.BeeKEMVariants.D1.Stream.Measured
public import Proofs.BeeKEMVariants.D1.Operation.Correctness

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire ScalarTransfer.KeyLaw UniformEntry
open scoped ENNReal
attribute [local instance] Play.Tape.space

variable (p : Inputs S W m t r) {B : ℕ → Type} (C : D1Port.Family P bits m r B)
    (cap : ℕ → ℕ) (a : Machine.Program)

structure Standard : Prop where
  same : ∀ z, D1.player (q := t) C z = D1.player (q := t) (D1Port.family S W m r a) z
  law : ∀ z k (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop),
    (D1.law p z).real {o | E ((D1.game p z).run (D1.player (q := t) C z) k w o)} =
      probability p a z k w E
  security : ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
    let game := D1.game p z
    let player := D1.player (q := t) C z
    ENNReal.ofReal (game.ki (D1.law p z) player k) ≤ ε z ∧
    ENNReal.ofReal (game.advantage (D1.law p z) player k - 1/2) ≤ ε z ∧
    ENNReal.ofReal (ki p a z k) ≤ ε z ∧
    ENNReal.ofReal (advantage p a z k - 1/2) ≤ ε z
  correct : ∀ z k (w : ℕ → Bool) (o : D1.Tapes S m t r z),
    let final := (D1.game p z).run (D1.player (q := t) C z) k w o
    final.autoWin = false ∧
    final = Play.observed (D1.prefixAt p C z k w o (D1Bounds.Q t z)) (C z o.1) ∧
    ∀ j ≤ D1Bounds.Q t z, D1Correct.Correct p z k (Recover.lane S z o.2.2)
      (D1.prefixAt p C z k w o j).1
  execute : ∀ z k w (tape : Bits (r z)) (clock : Fin (t z+1) → Bits (bits z)) u,
    let d := program a z (m z) (List.ofFn tape)
    let x := Stage.anchorAt m z
    ∃ X I, Measured p x (D1Port.family S W m r a z tape) d k w clock u X I (cap z) ∧
      (D1.game p z).run (D1.player (q := t) C z) k w (tape,clock,X) =
        result d (sampled p d x k w clock u (t z+1))

theorem standard (fit : ∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z)
    (safe : Requirements.Conforms p C) (legal : D1Port.Uniform S W m t r C) :
    ∃ driver, Standard p C cap driver := by
  obtain ⟨driver,rep⟩ := D1Port.represents legal
  have play (z : ℕ) : D1.player (q := t) C z =
      D1.player (q := t) (D1Port.family S W m r driver) z := by
    unfold D1.player Play.adapt
    exact congrArg Play.Tape.player (funext fun u ↦ (rep z u).symm)
  refine ⟨driver,play,?_,?_,?_,?_⟩
  · intro z k w E
    rw [play]
    exact probability_eq p driver z k w E
  · obtain ⟨ε,small,all⟩ := safe
    refine ⟨ε,small,?_⟩
    intro z k pos
    obtain ⟨left,right,_⟩ := all z k pos
    dsimp only
    refine ⟨left,right,?_,?_⟩
    · rw [← ki_eq, ← play]
      exact left
    · rw [← advantage_eq, ← play]
      exact right
  · intro z k w o
    exact ⟨D1.dependable p C z k w o,D1.correctness p C z k w o⟩
  intro z k w tape clock u d x
  have sim := simulates S W z driver (m z) (List.ofFn tape)
  obtain ⟨X,I,witness⟩ := Stream.witness p sim x k w clock u
  have ph := physical p x _ d k w clock u X I (fit z) sim witness
  refine ⟨X,I,measured (fit z) sim ph,?_⟩
  rw [play]
  exact (actual_run p driver z k w tape clock X).trans witness.output
end BeeKEMVariants.Dynamic.Stream
end
