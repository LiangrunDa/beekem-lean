module

public import Proofs.BeeKEM.PPT.Frontier.EditFinal
public import Proofs.BeeKEM.Security.SelectLevelsMixedBounds

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open Replay.Mixed (Seed encode Agrees)
open Cover (touched)

namespace Digits

def length (h : Nat) := Nat.clog 2 (h+1)

def width (M Q h : Nat) := M + 1 + (Q+1) * length h

def head (Q h : Nat) (x : User M) : Fin (width M Q h) := x.castAdd _

def place (M h : Nat) (i : Wide.Slot Q) (l : Fin (length h)) : Fin (width M Q h) :=
  Fin.natAdd (M+1) (finProdFinEquiv (i,l))

def digit (h j : Nat) : Fin (h+1) := ⟨min h j,Nat.lt_succ_of_le (min_le_left ..)⟩

def seed (M Q h : Nat) (v : Bits (width M Q h)) : Seed M Q h :=
  (fun x ↦ v (head Q h x),fun i ↦ digit h (rank (length h) (v ∘ place M h i)).val)

def sheet (h : Nat) (i : Wide.Slot Q) (j : Fin (2 ^ width M Q h)) : Profile M Q :=
  encode i (seed M Q h ((rank _).symm j))

open Classical in
noncomputable def probe (h k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (j : Fin (2 ^ width M Q h)) : Bool :=
  decide ((Evidence.byLog Q h k x).Valid (sheet h i j))

theorem probe_iff (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (j : Fin (2 ^ width M Q h)) :
    probe h k i x j = true ↔ (Evidence.byLog Q h k x).Valid (sheet h i j) := by
  simp only [probe,decide_eq_true_eq]

def price (h : Nat) (i : Wide.Slot Q) (x : Transcript (User M)) : Nat :=
  2 ^ ((touched i x.log).toLeft.card + (touched i x.log).toRight.card * length h)

end Digits

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
