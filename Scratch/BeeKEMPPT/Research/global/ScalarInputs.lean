import Scratch.BeeKEMPPT.Research.global.ScalarSeal
import Scratch.BeeKEMPPT.Research.global.ScalarCPA

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Machine

variable {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {H : ∀ z, Payload (R z) (copies z) (bits z)} {W : Wire R}
    (p : Inputs S W m q r) (prog : Payload.Program S H)
    (hn : ComputableInPolyTime copies encUnary encUnary)

def program : PPT.Local where
  pair := generate S copies p.program
  share := agree copies bits p.program
  encrypt := sealAll S copies p.program prog.encode

include hn in
theorem algorithms : Algorithms (setup S H) (wire S H W) (program p prog) where
  time := ⟨generate_time p.size p.good.time hn, agree_time p.good.time hn p.size.secret,
    sealAll_time prog p.size p.good.time hn⟩
  keys := generate_correct H p.good.keys
  share := agree_correct H p.good.share
  encrypt := sealAll_correct prog p.good.encrypt

def inputs : Inputs (setup S H) (wire S H W) m q r where
  size := sizes S H p.size hn prog.length
  program := program p prog
  good := algorithms p prog hn
  coin := codec S H

def boxes : Boxes (inputs p prog hn) where
  encrypt := (program p prog).encrypt
  time := (algorithms p prog hn).time.encrypt
  ok := seal_correct S H W (program p prog) (algorithms p prog hn).encrypt

end Proofs.BeeKEM.Security.ScalarTransfer.Product
