module

public import Proofs.BeeKEMVariants.D1.Scan.Accurate
public import Proofs.BeeKEMVariants.D1.Scan.Final

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller
open Proofs.BeeKEM.Variants.C1

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (a : Fields.Machine.Program)

def collect :=
  Fold.read encoding (init p a) (advanceRow p a) (cap p a) (Q p) (observe p a)

theorem collect_time : ComputableInPolyTime (collect p a) Fold.encoding observationEncoding :=
  Fold.read_time (init_time p a) (advanceRow_time p a) (cap_time p a)
    (Q_time p (ComputableInPolyTime.id' (encIn := Fold.encoding))) (observe_time p a)

theorem collect_matches : Matches p a (collect p a) := by
  intro z₀ k₀ _ _ j₀ s w u _ _ d
  exact (Fold.read_eq encoding (init p a) (advanceRow p a) (cap p a) (Q p) (observe p a)
    (input p z₀ k₀ j₀ s w u d) (Q_input p z₀ k₀ j₀ s w u d)
    (code W z₀ (trace p a z₀ k₀ j₀ s w u d) j₀)
    (init_eq p a z₀ k₀ j₀ s w u d) (advanceRow_eq p a z₀ k₀ j₀ s w u d)
    (fun i ↦ code_length p a z₀ k₀ j₀ s w u d (i.val+1) i.isLt)).trans
      (observe_eq p a z₀ k₀ j₀ s w u d)

include p in
theorem implements (d : ℕ) :
    ∃ R : UniformChoice.Code, Implements S W (Stage.deploy (D1Port.family S W m r a) q)
    (Stage.positions q m) d R :=
  ⟨_,(collect_matches p a).implements (collect_time p a) d⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

include p in
theorem uniform (secure : HKR S W)
    {A : ℕ → Type} {C : D1Port.Family P bits m r A} (ok : D1Port.Uniform S W m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|) :=
  guarantee p secure (fun player ↦ ⟨collect p player,collect_time p player,
    collect_matches p player⟩) ok

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
