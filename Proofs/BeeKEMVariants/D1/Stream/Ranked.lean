module

public import Proofs.BeeKEMVariants.D1.Stream.Deployment
public import Proofs.BeeKEMVariants.D1.Simulation.Instantiation

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Augmented

open Cslib Turing.MultiTapeTM ComputableInPolyTime ScalarTransfer
open D1Wire Feedback D1Transit
variable {s l cap : ℕ → ℕ}
open Requirements.Instantiation

theorem ranked {order n seed : ℕ → ℕ} [∀ z, NeZero (order z)]
    (d : Ranked order n seed) (e : Stretch seed n)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r)
    (ddh : d.DDH) (prg : PRG e) :
    Deployment ((d.source e).inputs hm ht hr) :=
  from_source (d.source e) hm ht hr (d.hkr e ddh prg)
end Augmented

end BeeKEMVariants.Dynamic.Stream
end
