module

public import Proofs.BeeKEMVariants.D1.Scan.Step

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller
open Proofs.BeeKEM.Variants.C1

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (a : Fields.Machine.Program)

def observe (v : Fold.Input × State) : Observation :=
  let x := v.1
  let st := v.2
  let mem := st.2.2.1
  let endBit := D1Logic.accept st.1.1 (k x)
    (D1PortRun.stop a (M p x) mem) (D1PortRun.guess a (M p x) mem)
  Roll.observation (B p x) (slot p x) st.2.2.2.1 st.2.2.2.2.1 endBit st.2.2.2.2.2

theorem observe_time : ComputableInPolyTime (observe p a)
    (encProd Fold.encoding encoding) observationEncoding := by
  have v := ComputableInPolyTime.id' (encIn := encProd Fold.encoding encoding)
  have x := v.fst'
  have st := v.snd'
  have tail := st.snd'.snd'.snd'
  have hm := M_time p x
  have mem := st.snd'.snd'.fst'
  have hbit := D1Logic.accept_time st.fst'.fst' (k_time x)
    (D1PortRun.stop_time a hm mem) (D1PortRun.guess_time a hm mem)
  exact Roll.observation_time (B_time p x) (slot_time p x) tail.fst' tail.snd'.fst'
    hbit tail.snd'.snd'

variable (z₀ k₀ : ℕ) (j₀ : Fin (D1Bounds.Q q z₀)) (s : Bool) (w u : Word)
    (d : Env (D1Bounds.B q m z₀) (MaterialAt P bits z₀))

local notation "raw" => input p z₀ k₀ j₀ s w u d
local notation "tr" => trace p a z₀ k₀ j₀ s w u d

theorem observe_eq :
    observe p a (raw,code W z₀ tr j₀ (D1Bounds.Q q z₀)) =
      Sensor.snapshot (tr).π (tr).lane (tr).machine (tr).t (tr).ideal
        (Birth.session (D1Bounds.M m z₀) j₀) := by
  have hc : (tr).client = D1Port.client S W a z₀ (m z₀) w := rfl
  exact Roll.assemble tr j₀ (D1Batch.prior_eq tr) rfl (D1PortRun.accept_eq hc) rfl

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
