module

public import Proofs.BeeKEMVariants.D1.Stream.Account

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire Cslib Turing.MultiTapeTM
attribute [local instance] Play.Tape.space

variable (p : Inputs S W m t r) {B : ℕ → Type} (client : D1Port.Family P bits m r B)

structure Execution (cap : ℕ → ℕ) (a : Machine.Program) : Prop where
  player : ∀ z, D1.player (q := t) client z =
    D1.player (q := t) (D1Port.family S W m r a) z
  law : ∀ z k (w : ℕ → Bool) (E : Transcript (Fin (m z+1)) → Prop),
    (D1.law p z).real {o | E ((D1.game p z).run (D1.player (q := t) client z) k w o)} =
      probability p a z k w E
  execution : ∀ z k w (tape : Bits (r z)) (clock : Fin (t z+1) → Bits (bits z)) u,
    let d := program a z (m z) (List.ofFn tape)
    let x := Stage.anchorAt m z
    ∃ X I, Account p x (D1Port.family S W m r a z tape) d k w clock u X I (padded id (cap z)) ∧
      (D1.game p z).run (D1.player (q := t) client z) k w (tape,clock,X) =
        result d (sampled p d x k w clock u (t z+1))

theorem execution :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {B : ℕ → Type} {client : D1Port.Family P bits m r B},
        D1Port.Uniform S W m t r client → ∃ a, Execution p client cap a := by
  obtain ⟨cap,time,all⟩ := accounts p
  refine ⟨cap,time,?_⟩
  intro B f legal
  obtain ⟨a,eq⟩ := D1Port.represents legal
  have play : ∀ z, D1.player (q := t) f z =
      D1.player (q := t) (D1Port.family S W m r a) z := by
    intro z
    unfold D1.player Play.adapt
    exact congrArg Play.Tape.player (funext fun u ↦ (eq z u).symm)
  refine ⟨a,play,?_,?_⟩
  · intro z k w E
    rw [play]
    exact probability_eq p a z k w E
  intro z k w tape clock u d x
  obtain ⟨X,I,acc⟩ := all (simulates S W z a (m z) (List.ofFn tape)) x k w clock u
  refine ⟨X,I,acc,?_⟩
  rw [play]
  exact (actual_run p a z k w tape clock X).trans acc.output

def StreamGuarantee : Prop :=
  ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
    ∀ {B : ℕ → Type} {client : D1Port.Family P bits m r B},
      D1Port.Uniform S W m t r client →
        ∃ a, Secure p a ∧ Execution p client cap a

theorem source_guarantee {L : ℕ → ℕ} (d : Requirements.Source L bits)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r)
    (secure : Requirements.WordHKR L bits d.gen d.derive) :
    StreamGuarantee (d.inputs hm ht hr) := by
  obtain ⟨cap,time,all⟩ := execution (d.inputs hm ht hr)
  refine ⟨cap,time,?_⟩
  intro B f legal
  obtain ⟨a,exec⟩ := all legal
  exact ⟨a,source_security a d hm ht hr secure,exec⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem guarantee (h : HKR S W) : StreamGuarantee p := by
  obtain ⟨cap,time,all⟩ := execution p
  refine ⟨cap,time,?_⟩
  intro B f legal
  obtain ⟨a,exec⟩ := all legal
  exact ⟨a,security p a h,exec⟩

end BeeKEMVariants.Dynamic.Stream
end
