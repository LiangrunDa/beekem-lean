import Scratch.BeeKEMPPT.ScalarTransfer
import Proofs.BeeKEM.PPT.Frontier.Fields

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open PPT PPT.Frontier Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ}

def write (S : Setup P bits) (W : Wire P) (z : ℕ) {D N : ℕ}
    (a : Packet (P z) D N) : Word :=
  pair (pair (arr fun i ↦ pairCode S W z (a.old i)) (publicCode W z a.focus))
    (arr fun j ↦ cipherCode W z (a.cells j))

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine
