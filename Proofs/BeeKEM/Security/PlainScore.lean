module

public import Proofs.BeeKEM.Security.PlainMain
public import Proofs.BeeKEM.Security.LiveTaggedScore
public import Proofs.BeeKEM.Security.VaryProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

variable {q h hh K e S} {M : Nat} {B : Players (User M) P bits}

theorem automatic_small (joint : Reliable (fun _ ↦ M) q h hh K e S B) (b : Bool) :
    UniformSmall ((protocol q h hh K e S M).experiment.autoRate B b) := by
  obtain ⟨f, small, bound⟩ := joint
  refine ⟨f, small, fun z k hk ↦ ?_⟩
  rw [Family.autoRate, Game.automatic, ofReal_measureReal]
  exact le_trans (measure_mono fun _ he ↦ Or.inr he.2) (bound z k hk (fun _ ↦ b))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem certified (proof :
    UniformSmall (advantage (fun _ ↦ M) q h hh K e S B) ∧
    Reliable (fun _ ↦ M) q h hh K e S B) :
    let D := protocol q h hh K e S M
    D.experiment.Indistinguishable B ∧ (D.runs B).Correct D.experiment.law ∧
      UniformSmall (D.experiment.excess B) := by
  have sec : (protocol q h hh K e S M).experiment.Indistinguishable B :=
    ⟨(protocol q h hh K e S M).observable B, proof.1⟩
  exact ⟨sec, proof.2.correct, sec.excess_of_automatic (automatic_small proof.2)⟩

theorem secure_full {efficient : Players (User M) P bits → Prop} (proof : ∀ B, efficient B →
    UniformSmall (advantage (fun _ ↦ M) q h hh K e S B) ∧
    Reliable (fun _ ↦ M) q h hh K e S B) :
    let D := protocol q h hh K e S M
    D.experiment.Secure efficient ∧ ∀ B, efficient B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  ⟨fun B ok ↦ (certified (proof B ok)).1, fun B ok ↦ (certified (proof B ok)).2⟩

end Proofs.BeeKEM.Security.Live.Wide.Plain
