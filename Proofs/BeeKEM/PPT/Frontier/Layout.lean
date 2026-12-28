module

public import Proofs.BeeKEM.PPT.Frontier.Atoms
public import Proofs.BeeKEM.PPT.Frontier.Combine
public import Proofs.BeeKEM.PPT.Frontier.Address
public import Proofs.BeeKEM.PPT.Frontier.Work

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Oracle.RandomBits
open ComputableInPolyTime

structure Inputs {P : Nat → Suite} {bits : Nat → Nat} (S : Setup P bits)
    (W : Wire P) (m q r : Nat → Nat) where
  size : Sizes S m q r
  program : Local
  good : Algorithms S W program
  coin : CoinCodec S

namespace Inputs

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def pairs := Source.pairs p.size p.good.time p.good.keys
def publicKeys := Source.publicKeys p.size p.good.time p.good.keys
def keys := Source.keys p.size
def coins := Source.coins p.size p.coin

def extra : Source (S.T.extra m q (Varying.height q)) :=
  (p.keys.vector p.size.size).both (p.coins.vector p.size.size)

def protocol : Source (S.T.protocol m q (Varying.height q)) :=
  let labels := p.pairs.array (fun z ↦ Wide.code (m z) (q z) (Varying.height q z)) p.size.size
  let row := (p.publicKeys.both p.pairs).both (p.extra.vector p.size.height)
  labels.both (row.vector (unary_add' p.size.queries (.const 1)))

def reserve : Source (Oracle.RandomBits.reserve S.T bits m q (Varying.height q)) :=
  let n := unary_add' p.size.queries (.const 1)
  let g := Source.bits p.size.secret
  let side := p.protocol.both (g.array (fun z ↦ number (q z+1)) n)
  (side.both g).both ((g.vector p.size.height).vector n)

def pool : Source (Oracle.RandomBits.pool S.T bits m q (Varying.height q)) :=
  let head := (p.publicKeys.both p.pairs).both (Source.bits p.size.secret)
  (head.both p.reserve).both ((p.pairs.both p.extra).vector p.size.height)

def original : Source (Oracle.RandomBits.original S.T bits m q (Varying.height q)) :=
  p.pool.both ((Source.bits p.size.secret).vector p.size.height)

def tagged : Source (Oracle.RandomBits.tagged S.T bits m q (Varying.height q)) :=
  p.pool.both (p.keys.vector p.size.height)

variable {Q : Nat → Nat} (pos : ComputableInPolyTime Q encUnary encNat)
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {n : Nat → Nat}

def shared (g : Source G) (hn : ComputableInPolyTime n encUnary encUnary) :
    Source (keySamples S.T G Q (Varying.height q) n) :=
  let pairs := p.pairs.both (p.pairs.vector hn)
  let tape := g.both (pairs.both ((p.keys.vector hn).both (p.coins.vector hn)))
  (Source.address pos p.size.height).both ((Source.position hn).both tape)

def encrypted (g : Source G) :
    Source (cipherSamples S.T G Q (Varying.height q) (sizes m q (Varying.height q))) :=
  let pub := p.publicKeys.both (p.publicKeys.vector p.size.size)
  let tape := (g.both pub).both p.extra
  (Source.address pos p.size.height).both ((Source.position p.size.size).both tape)

def publicSamples : Source (Original.publicSamples S.T bits m q (Varying.height q) Q) :=
  let sample := p.pool.both (p.publicKeys.vector p.size.size)
  let side := (sample.both ((Source.bits p.size.secret).vector p.size.height)).both p.extra
  ((Source.address pos p.size.height).both side).both p.publicKeys

def flexKey := p.shared pos p.tagged (unary_add' p.size.size (.const 1))
def flexCipher := p.encrypted pos p.tagged
def rawKey := p.shared pos p.original p.size.size
def rawCipher := p.encrypted pos p.original

end Inputs

end Proofs.BeeKEM.Security.PPT.Frontier
