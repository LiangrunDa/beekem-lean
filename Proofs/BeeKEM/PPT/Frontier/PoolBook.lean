module

public import Proofs.BeeKEM.PPT.Frontier.LearnFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training.Pool

variable {P : Nat → Suite} {bits m q r N d L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Neighborhood (Coord value Sub)

abbrev Signals (S : Setup P bits) (m q r L : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Wide.Slot (q z) →
    Fin (L z) → Draws S m q z → Mask (m z) (q z)

abbrev Input := Layers.Card × Nat × Word × Nat
def encoding := encProd Layers.cardEncoding (encProd encUnary (encProd encBits encUnary))

structure Program (F : Signals S m q r L) where
  cardTime : ComputableInPolyTime L encUnary encUnary
  run : Input → Bool
  time : ComputableInPolyTime run encoding encBool
  correct (t : Layers.Seat m q r) (l : Fin (L t.z)) (v : Draws S m q t.z)
      (c : Coord (m t.z) (q t.z)) :
    run (Layers.card t,l.val,List.ofFn ((rank _).symm v),(finSumFinEquiv c).val) =
      value (F t.z t.k t.a t.i l v) c

def pool {M Q n : Nat} (f : Fin n → Mask M Q) : Mask M Q where
  initial x := (List.ofFn fun j ↦ (f j).initial x).any id
  row i := (List.ofFn fun j ↦ (f j).row i).any id

theorem pool_iff {M Q n : Nat} {f : Fin n → Mask M Q} {c : Coord M Q} :
    value (pool f) c = true ↔ ∃ j, value (f j) c = true := by
  cases c <;> simp [pool,value,List.mem_ofFn]

def table (F : Signals S m q r L) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (n : Nat) (v : Fin ((2 ^ width S m q z)^n)) (l : Fin (L z)) :=
  pool fun j ↦ F z k a i l (finFunctionFinEquiv.symm v j)

def plan (F : Signals S m q r L) (N : Nat → Nat) :
    Moving.Plans m q L (tape S m q r N) :=
  fun z k a i ↦ {
    policy l := Ranking.frozen (table F z k (label S m q r N z a).1 i (N z)
      (label S m q r N z a).2 l)
    test _ _ := false
  }

def found (F : Signals S m q r L) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (n : Nat) (v : Fin ((2 ^ width S m q z)^n))
    (x : Transcript (User (m z))) : Prop :=
  ∃ l, Online.Covers (table F z k a i n v l) (pos z) k i x

def sampled (F : Signals S m q r L) (N : Nat → Nat) :
    Records.Criteria m q (tape S m q r N) :=
  fun z k u i x ↦
    let a := label S m q r N z u
    Every (Q := q z) (pos z) k x ∧ found F z k a.1 i (N z) a.2 x

theorem explains (F : Signals S m q r L) (N : Nat → Nat) :
    Moving.Explains (gate m q) (plan F N) (sampled F N) := by
  intro z k _ _ a i x run hit
  rw [Moving.pass,gate_iff m q z k (toss a) i x run hit]
  rfl

end Training.Pool

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
