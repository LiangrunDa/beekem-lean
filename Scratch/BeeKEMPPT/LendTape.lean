module

public import Scratch.BeeKEMPPT.LendClient

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (rank)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def width (bits m q r : Nat → Nat) : Nat → Nat :=
  Copies.seatWidth bits m q r

theorem width_time (p : Inputs S W m q r) :
    ComputableInPolyTime (width bits m q r) encUnary encUnary :=
  Copies.seatWidth_time p

private theorem digits_value (w : Word) {n : Nat} (h : w.length = n) :
    List.ofFn (fun i : Fin n ↦ w.get (i.cast h.symm)) = w := by
  subst n
  exact List.ofFn_get w

def joint (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (u : Copies.Bank (P z) (m z) (q z)) :
    Fin (Phase.Private.count (width bits m q r) z) :=
  let w := pair (toss t) (Copies.encode S z u)
  rank _ (fun i ↦ w.get (i.cast (Copies.seatWord_length S m q r z t u).symm))

theorem joint_value (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (u : Copies.Bank (P z) (m z) (q z)) :
    toss (joint S m q r z t u) = pair (toss t) (Copies.encode S z u) := by
  simp only [toss, joint, Equiv.symm_apply_apply]
  exact digits_value _ (Copies.seatWord_length S m q r z t u)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
