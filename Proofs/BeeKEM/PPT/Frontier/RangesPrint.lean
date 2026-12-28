module

public import Proofs.BeeKEM.PPT.Frontier.RangesPlan
public import Proofs.BeeKEM.PPT.Frontier.RangesRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

open Phase.Private (count flexPlayer totalFlex)
open Moving (available)
open After (OnAccept missed)
open Records.Digits (full)
open Layers (Seat card cardEncoding)

def start (m q : Nat → Nat) (d : Nat) (x : Moving.Label) :=
  let z := x.1.1.1.1
  init (m z) (q z) d x.2

def follow (m q : Nat → Nat) (d : Nat) (x : Moving.Label × Word) :=
  let z := x.1.1.1.1.1
  rows (m z) (q z) d x.1.2 x.2

noncomputable def printer (p : Inputs S W m q r) (d : Nat) : Moving.Printed (plans m q r d) where
  count := width_time d p.size.members p.size.queries
  initial := start m q d
  initTime := by
    have a := ComputableInPolyTime.fst cardEncoding encUnary
    have z := a.fst'.fst'.fst'
    exact init_time d (p.size.members.comp z) (p.size.queries.comp z)
      (ComputableInPolyTime.snd cardEncoding encUnary)
  initValue t j := init_value _ _ d j.val
  read := follow m q d
  readTime := by
    have a := ComputableInPolyTime.fst Moving.labelEnc encBits
    have tr := ComputableInPolyTime.snd Moving.labelEnc encBits
    have z := a.fst'.fst'.fst'.fst'
    exact rows_time d (p.size.members.comp z) (p.size.queries.comp z) a.snd' tr
  readValue t j x ok := rows_value d j.val x ok
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
