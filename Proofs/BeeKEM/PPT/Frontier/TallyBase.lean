module

public import Proofs.BeeKEM.PPT.Frontier.CopyFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

variable {τ : Type}

def view (hh : 0 < H) (c : Coord M Q) (enc : P.DK → Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (i : Wide.Slot Q) (bit : Bool) (A : Player P N M)
    (s : Plain.Reserve P N M Q H) :=
  let j := index c
  let y := s.1.1.1
  Online.record hh (Select.derived enc) fill k pad i j bit (Training.pool y) s (Derived.tags y j)
    A (frames y j) (s.2 j) (Copies.pick c)

abbrev Policy (P : Suite) (M Q N : Nat) (τ : Type) :=
  (Wide.Slot Q → P.PK) → Actor (User M) (Response (User M) P N) τ

def test (C : Policy P M Q N τ) (hh : 0 < H) (c : Coord M Q)
    (enc : P.DK → Bits N) (fill : P.SK) (k : Nat) (pad : Bits N) (b : Bool)
    (u : Bank P M Q) (s : Plain.Reserve P N M Q H) : Bool :=
  evaluate k (reportCode Q (view hh c enc fill k pad (offset Q b) b
    (hidden u (C (Derived.tags s.1.1.1)) fill k) s))

def replay (C : Policy P M Q N τ) (hh : 0 < H) (c : Coord M Q)
    (enc : P.DK → Bits N) (fill : P.SK) (k : Nat) (pad : Bits N) (b : Bool)
    (d : Nat) (s t : Plain.Reserve P N M Q H) : Bool :=
  test C hh c enc fill k pad b (tableFor hh d s t) s

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
