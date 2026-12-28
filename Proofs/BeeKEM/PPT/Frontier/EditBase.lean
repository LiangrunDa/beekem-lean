module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyActive
public import Proofs.BeeKEM.Security.SelectLevelsTraceLeast
public import Proofs.BeeKEM.PPT.Frontier.Mark

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

namespace Edits
open Neighborhood (Coord)
open Replay.Nearby (active mem_active)

def alphabet (M Q h : Nat) := Neighborhood.radix M Q * (h+1)

def width (M Q h d : Nat) := alphabet M Q h ^ d

def lookup (M Q h c x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    if c % Neighborhood.radix M Q = x then c / Neighborhood.radix M Q % (h+1)
    else lookup M Q h (c / alphabet M Q h) x d

def row (M Q h d c i j : Nat) :=
  if j = i then h else lookup M Q h c (M+1+j) d

def init (M Q h d c x : Nat) := decide (0 < lookup M Q h c x d)

def sheet (h d : Nat) (i : Wide.Slot Q) (c : Fin (width M Q h d)) : Profile M Q where
  initial x := init M Q h d c.val x.val
  keep j := row M Q h d c.val i.val j.val

theorem deep (h d : Nat) (i : Wide.Slot Q) (c : Fin (width M Q h d)) :
    (sheet h d i c).keep i = h := by simp [sheet,row]

theorem positive (M Q h d : Nat) : 0 < width M Q h d :=
  Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

def easy (hh : 0 < h) (k d : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :=
  (Evidence.byLog Q h k t).optimal.keep i = h ∧
    (active i (TracePlan.required hh i t)).card ≤ d

end Edits

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
