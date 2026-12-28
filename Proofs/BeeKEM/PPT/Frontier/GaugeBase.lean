module

public import Proofs.BeeKEM.PPT.Frontier.MachineFinal
public import CslibFrontier.Crypto.Computational.UniformChoice

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open scoped NNReal

namespace Gauge

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {f : Tally.Reader}

noncomputable def draw (p : Inputs S W m q r) (b : Bool) (z : Nat) : ProbComp Word := do
  let u ← BitString.sampleList (S.pairs z).length
  let v ← BitString.sampleList (S.pairs z).length
  let a := p.program.pair (z,u)
  let y := p.program.pair (z,v)
  return pair a.1 (if b then a.2 else y.2)

noncomputable def run (N : Nat → Nat) (f : Tally.Reader)
    (z k : Nat) (x : Word) : ProbComp Bool := do
  let t ← BitString.sampleList (N z)
  return f (((z,k),x),t)

def index (q : Nat → Nat) (z i : Nat) : Nat :=
  clipped q z (i+1)

noncomputable def test (p : Inputs S W m q r) (N : Nat → Nat) (f : Tally.Reader)
    (z : Nat) : Word → ProbComp Bool :=
  UniformChoice.test (q z+2) (draw p true z) (draw p false z)
    (fun i ↦ run N f z (index q z i))

noncomputable def advantage (p : Inputs S W m q r)
    (a : Nat → Word → ProbComp Bool) (z : Nat) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage (draw p true z >>= a z).eval (draw p false z >>= a z).eval

theorem index_pos (q : Nat → Nat) (z i : Nat) : 1 ≤ index q z i :=
  clipped_pos q z (Nat.succ_pos i)

theorem index_le (q : Nat → Nat) (z i : Nat) : index q z i ≤ q z+2 :=
  clipped_le q z _

theorem index_eq {z k : Nat} (pos : 1 ≤ k) (le : k ≤ q z+2) : index q z (k-1) = k := by
  change min (k-1+1) (q z+2) = k
  omega

end Gauge

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
