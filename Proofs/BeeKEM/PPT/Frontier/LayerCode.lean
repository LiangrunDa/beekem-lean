module

public import Proofs.BeeKEM.PPT.Frontier.LayerCells
public import Proofs.BeeKEM.PPT.Frontier.LayerService

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

abbrev Card := ((Nat × Nat) × Word) × Nat
def cardEncoding := encProd (encProd (encProd encUnary encUnary) encBits) encUnary

def card (t : Seat m q r) : Card := (((t.z,t.k),toss t.a),t.i.val)

structure Printed {L : Nat → Nat} (G : Plans m q (Varying.height q) L r) where
  rows : ComputableInPolyTime L encUnary encUnary
  entry : Card × Nat → ProfileCode
  fast : ComputableInPolyTime entry (encProd cardEncoding encUnary) profileEncoding
  correct : ∀ (t : Seat m q r) (a : Fin (L t.z)),
    entry (card t,a.val) = profileCode (((G t.z t.k).groups t.a t.i).profile a)
  pick : Card × Word → Nat
  time : ComputableInPolyTime pick (encProd cardEncoding encBits) encUnary
  value : ∀ (t : Seat m q r) (x : Transcript (User (m t.z))),
    DagBound (q t.z) x.dag →
    pick (card t,reportCode (q t.z) x) = ((G t.z t.k).groups t.a t.i).part t.i x

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
