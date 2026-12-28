module

public import Proofs.BeeKEMVariants.D1.Simulation.RequirementsPlay
public import Proofs.BeeKEMVariants.D1.Scan.Uniform

@[expose] public section

namespace BeeKEMVariants.Dynamic.Requirements

open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier BeeKEMVariants.Dynamic.Embedding

variable {P : ℕ → Suite} {n L m q r : ℕ → ℕ} {S : Setup P n} {W : Wire P}
    {A : ℕ → Type}

theorem scans (p : Inputs S W m q r) : Scanners p :=
  fun a ↦ ⟨Sensor.Entry.collect p a, Sensor.Entry.collect_time p a,
    Sensor.Entry.collect_matches p a⟩

theorem word_game (p : Inputs S W m q r)
    (secure : WordHKR (fun z ↦ (S.pairs z).length) n p.program.pair p.program.share)
    {C : D1Port.Family P n m r A} (ok : D1Port.Uniform S W m q r C) : Conforms p C :=
  conforms p C (conclude p secure (scans p) ok)

theorem Source.game (d : Source L n) (hm : Source.Fast m) (hq : Source.Fast q)
    (hr : Source.Fast r) (secure : WordHKR L n d.gen d.derive)
    {C : D1Port.Family d.suite n m r A} (ok : D1Port.Uniform d.setup d.wire m q r C) :
    Conforms (d.inputs hm hq hr) C :=
  word_game (d.inputs hm hq hr) secure ok

theorem Source.machine (d : Source L n) (hm : Source.Fast m) (hq : Source.Fast q)
    (hr : Source.Fast r) (secure : WordHKR L n d.gen d.derive) (a : Fields.Machine.Program) :
    Conforms (d.inputs hm hq hr) (D1Port.family d.setup d.wire m r a) :=
  d.game hm hq hr secure (D1Port.family_uniform _ _ _ hm)

end BeeKEMVariants.Dynamic.Requirements
