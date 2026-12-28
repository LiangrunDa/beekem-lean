module

public import Proofs.BeeKEM.PPT.Frontier.BeforeFinal
public import Proofs.BeeKEM.Security.SelectLevelsFoldChargePrice

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

def radix (M Q : Nat) := (M+1)*(2*((Q+2)*((Q+2)*(Q+2))))

def width (M Q d : Nat) := radix M Q ^ d

def atom (M Q j : Nat) : RunBook.Atom M Q :=
  let y := j / (M+1)
  let z := y / 2
  (⟨j % (M+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,decide (y % 2 = 1),
    ⟨z % (Q+2),Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨(z/(Q+2)) % (Q+2),Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨(z/(Q+2)/(Q+2)) % (Q+2),Nat.mod_lt _ (Nat.succ_pos _)⟩)

def book (M Q : Nat) : (d j : Nat) → RunBook.Word M Q d
  | 0,_ => Fin.elim0
  | d+1,j => Fin.cons (atom M Q j) (book M Q d (j / radix M Q))

noncomputable def policy (M Q d j : Nat) : Policy M Q :=
  (RunBook.chart Q (RunBook.denies (book M Q d j))).policy

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
