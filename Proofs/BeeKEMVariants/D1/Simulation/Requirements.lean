module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorInput

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier BeeKEMVariants.Dynamic.Embedding
open scoped ENNReal

def experiment (L n : ℕ → ℕ) (generate : ℕ × Word → Word × Word)
    (derive : ℕ × Word × Word → Word) (real : Bool) (z : ℕ) : PMF Word :=
  (toss (L z)).bind fun u ↦ (toss (L z)).bind fun v ↦ (toss (n z)).map fun w ↦
    let x := generate (z,u)
    let y := generate (z,v)
    frame (frame (x.1,y.1),if real then derive (z,y.1,x.2) else w)

def WordHKR (L n : ℕ → ℕ) (generate : ℕ × Word → Word × Word)
    (derive : ℕ × Word × Word → Word) : Prop :=
  Crypto.ComputationallyIndistinguishable (experiment L n generate derive true)
    (experiment L n generate derive false)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

theorem countable_pk (W : Wire P) (z : ℕ) : Countable (P z).PK :=
  (W.pk z).injective.countable

theorem word_iff [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] :
    WordHKR (fun z ↦ (S.pairs z).length) bits p.program.pair p.program.share ↔ HKR S W := by
  have eq (b : Bool) : experiment (fun z ↦ (S.pairs z).length) bits
      p.program.pair p.program.share b = keyLaw S (Wire.keyInput S W frame) b :=
    funext (sample_key frame p.good.keys p.good.share b)
  rw [WordHKR,eq,eq,HKR]

def Scanners : Prop :=
  ∀ a : Fields.Machine.Program, ∃ collect : Sensor.Fold.Input → Sensor.Observation,
    ComputableInPolyTime collect Sensor.Fold.encoding Sensor.observationEncoding ∧
    Sensor.Entry.Matches p a collect

theorem conclude (secure : WordHKR (fun z ↦ (S.pairs z).length) bits
      p.program.pair p.program.share)
    (scan : Scanners p) {A : ℕ → Type} {C : D1Port.Family P bits m r A}
    (ok : D1Port.Uniform S W m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|) := by
  let : ∀ z, MeasurableSpace (P z).PK := fun _ ↦ ⊤
  let : ∀ z, MeasurableSpace (P z).SK := fun _ ↦ ⊤
  let : ∀ z, MeasurableSpace (P z).DK := fun _ ↦ ⊤
  let : ∀ z, MeasurableSpace (P z).Coins := fun _ ↦ ⊤
  let : ∀ z, Countable (P z).PK := countable_pk W
  let : ∀ z, MeasurableSingletonClass (P z).PK := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let : ∀ z, MeasurableSingletonClass (P z).SK := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let : ∀ z, MeasurableSingletonClass (P z).DK := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact Sensor.Entry.guarantee p ((word_iff p).mp secure) scan ok

end BeeKEMVariants.Dynamic.Requirements
end
