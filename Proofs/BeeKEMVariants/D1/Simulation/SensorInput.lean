module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorInputBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

variable (p : Inputs S W m q r) (a : Fields.Machine.Program)

theorem session_time :
    ComputableInPolyTime (session p) (encProd Endpoint.headerEncoding encUnary) encBool := by
  have x := ComputableInPolyTime.id' (encIn := encProd Endpoint.headerEncoding encUnary)
  exact Roll.sessionAt_time ((D1Bounds.M_time p.size.members).comp x.fst'.fst'.fst') x.snd'

def reader {collect : Fold.Input → Observation}
    (timed : ComputableInPolyTime collect Fold.encoding observationEncoding) : Reader :=
  ⟨collect,session p,timed,session_time p⟩

noncomputable def clients (_ : Inputs S W m q r) (a : Fields.Machine.Program)
    (z k : ℕ) (w : Word) :=
  Stage.actor (D1Port.client S W a z (m z) w) k (D1Bounds.Q q z) (Stage.anchorAt m z)

def Matches (collect : Fold.Input → Observation) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ D1Bounds.K q z → ∀ (j : Fin (D1Bounds.Q q z)) (s : Bool)
    (player ideals : Word), player.length = r z →
    ideals.length = D1Bounds.B q m z * bits z →
    ∀ d : Env (D1Bounds.B q m z) (MaterialAt P bits z),
      collect (input p z k j s player ideals d) =
        let tr := trace p a z k j s player ideals d
        Sensor.snapshot tr.π tr.lane tr.machine tr.t tr.ideal (Birth.session (D1Bounds.M m z) j)

section Compose
variable {p a} {collect : Fold.Input → Observation}
    (ok : Matches p a collect)
    (timed : ComputableInPolyTime collect Fold.encoding observationEncoding)
include ok

theorem Matches.scans :
    (reader p timed).Scans S W r (clients p a) (Stage.positions q m) := by
  intro z k low high j s player ideals hp hi
  constructor
  · intro d
    exact ok z k low high j s player ideals hp hi d
  intro b
  exact Roll.sessionAt_eq (Q := D1Bounds.Q q z) (M := D1Bounds.M m z) b

theorem Matches.correctAt (precision : ℕ) :
    Concrete.CorrectAt S W (clients p a) (Stage.positions q m) r precision
      (Endpoint.machine p (reader p timed).engine) :=
  Reader.correctAt (ok.scans timed) p precision

theorem Matches.implements (precision : ℕ) :
    Implements S W (Stage.deploy (D1Port.family S W m r a) q) (Stage.positions q m) precision
      (Concrete.code S p.size precision (Endpoint.machine p (reader p timed).engine)) :=
  (ok.correctAt timed precision).implements p.size

end Compose

section Uniform
open scoped ENNReal
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem guarantee (secure : HKR S W)
    (build : ∀ a : Fields.Machine.Program, ∃ collect : Fold.Input → Observation,
      ComputableInPolyTime collect Fold.encoding observationEncoding ∧ Matches p a collect)
    {A : ℕ → Type} {C : D1Port.Family P bits m r A} (ok : D1Port.Uniform S W m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|) := by
  apply D1Port.guarantee p secure _ ok
  intro a precision
  obtain ⟨collect,timed,sim⟩ := build a
  exact ⟨_,sim.implements timed precision⟩

end Uniform

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
