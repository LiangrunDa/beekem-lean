module

public import Proofs.BeeKEM.PPT.Frontier.PolarFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Influence

open Census (Board Voters Line)
open Finset Classical

variable {U : Type} {P : Suite} {n r : Nat}

def chosen (fill : P.SK) (k : Nat) (A : Voters U P n r) (J : Finset Nat) : Voters U P n r :=
  fun a ↦ Redact.adapt fill (Polar.mask U k J) 0 (A a)

variable [DecidableEq U]

noncomputable def margin (B : Board U P n) (A : Voters U P n r) (fill : P.SK)
    (l : Line U) (J : Finset Nat) : ℝ :=
  diff fun b ↦ B.freq (chosen fill B.window A J) b l

noncomputable def lines (B : Board U P n) (A : Voters U P n r) (fill : P.SK)
    (R : Finset Nat) : Finset (Line U) :=
  R.powerset.biUnion fun J ↦ B.scripts (chosen fill B.window A J)

def Depends (f : Finset Nat → ℝ) (R : Finset Nat) (x : Nat) : Prop :=
  ∃ J ⊆ R, f (insert x J) ≠ f J

noncomputable def support (f : Finset Nat → ℝ) (R : Finset Nat) : Finset Nat :=
  R.filter (Depends f R)

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
