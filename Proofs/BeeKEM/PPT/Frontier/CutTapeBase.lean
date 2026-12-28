module

public import Proofs.BeeKEM.PPT.Frontier.NestedFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.CutTape

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {z : Nat}

def extra (q : Nat → Nat) (z : Nat) := Nat.clog 2 (q z+1)

abbrev width (q r : Nat → Nat) := Extra.width r (extra q)

theorem extra_time (sz : Sizes S m q r) :
    ComputableInPolyTime (extra q) encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' sz.queries (.const 1))

theorem width_time (sz : Sizes S m q r) :
    ComputableInPolyTime (width q r) encUnary encUnary :=
  unary_add' sz.privateBits (extra_time sz)

def inputs (p : Inputs S W m q r) : Inputs S W m q (width q r) :=
  ⟨{ p.size with privateBits := width_time p.size }, p.program, p.good, p.coin⟩

def boxes (b : Boxes p) : Boxes (inputs p) := ⟨b.encrypt,b.time,b.ok⟩

abbrev Tape (q r : Nat → Nat) (z : Nat) := Fin (Phase.Private.count (width q r) z)

def first (t : Tape q r z) := (Extra.unpack r (extra q) z t.val).1

def position (t : Tape q r z) := (Extra.unpack r (extra q) z t.val).2.val

abbrev CutInput := ((Nat × Nat) × (Nat × Nat)) × Word

def cutEncoding :=
  encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits

def cut (q : Nat → Nat) (b : Bool) (u : CutInput) : Nat :=
  let z := u.1.1.1
  let a := u.1.1.2
  let d := u.1.2.1
  let i := ofBits u.2 % 2^extra q z
  if d < i + b.toNat then (PPT.window q (clipped q z a)).win z else 0

def start (q r : Nat → Nat) (u : Nat × Word) : Word :=
  BitString.lowBits (r u.1) (ofBits u.2 / 2^extra q u.1)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.CutTape
