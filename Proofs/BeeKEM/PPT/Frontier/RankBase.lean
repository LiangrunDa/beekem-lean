module

public import Proofs.BeeKEM.PPT.Frontier.MovingFinal
public import Proofs.BeeKEM.PPT.Frontier.RepeatFinal
public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

def part (v : User M → Fin n) (a : Fin (M+2)) : Finset (User M) :=
  Finset.univ.filter fun x ↦ a.val = M+1 ∨
    (v x).val < (v ⟨a.val % (M+1), Nat.mod_lt _ (Nat.succ_pos _)⟩).val

def span (M : Nat) := Nat.clog 2 (2*((M+1)*(M+1)))

def size (M : Nat) := (M+1) * span M

def width (M Q : Nat) := size M + size Q

def split (M : Nat) (v : Bits (size M)) (x : User M) : Fin (2 ^ span M) :=
  rank _ fun j ↦ v (finProdFinEquiv (x,j))

def users (M Q : Nat) (v : Bits (width M Q)) : User M → Fin (2 ^ span M) :=
  split M (fun l ↦ v (l.castAdd (size Q)))

def rows (M Q : Nat) (v : Bits (width M Q)) : Wide.Slot Q → Fin (2 ^ span Q) :=
  split Q (fun l ↦ v (Fin.natAdd (size M) l))

def mask (i : Wide.Slot Q) (v : Bits (width M Q)) (a : Fin (M+2)) (b : Fin (Q+2)) :
    Mask M Q :=
  Cuts.mask i (part (users M Q v) a) (part (rows M Q v) b)

def Fits (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M)) (d : Nat) :=
  Cuts.Full hh k i x ∧ Cuts.price hh k i x ≤ d

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
