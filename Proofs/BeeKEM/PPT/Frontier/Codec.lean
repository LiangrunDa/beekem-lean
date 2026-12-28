module

public import Proofs.BeeKEM.PPT.Frontier.Lengths
public import Proofs.BeeKEM.PPT.Frontier.Sources
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.Meter (Generator)
open Live.Wide.Select.Lottery.AddressSampler (rank)

structure Source {X : Nat → Type} (G : ∀ z, Generator (X z)) where
  code : ∀ z, X z → Word
  size : ComputableInPolyTime (fun z ↦ (G z).width) encUnary encNat
  read : Nat × Nat → Word
  time : ComputableInPolyTime read (encProd encUnary encNat) encBits
  value : ∀ z i, read (z,i.val) = code z ((G z).get i)

theorem rank_word {w : Nat} (t : IdealSecret.Bits w) :
    ofBits (List.ofFn t) = (rank w t).val := ofBits_ofFn t

theorem word_rank {w : Nat} (i : Fin (2 ^ w)) :
    BitString.lowBits w i.val = List.ofFn ((rank w).symm i) :=
  BitString.lowBits_eq_ofFn_equivFin_symm w i

structure CoinCodec {P : Nat → Suite} {bits : Nat → Nat}
    (S : Live.Phase.Learning.BatchFit.Prune.Sampling.Setup P bits) where
  code : ∀ z, (P z).Coins ↪ Word
  write : Nat × Word → Word
  time : ComputableInPolyTime write (encProd encUnary encBits) encBits
  value : ∀ z (t : IdealSecret.Bits (S.coins z).length),
    write (z,List.ofFn t) = code z ((S.coins z).run t).value

end Proofs.BeeKEM.Security.PPT.Frontier
