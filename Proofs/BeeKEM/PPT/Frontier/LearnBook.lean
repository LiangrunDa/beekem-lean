module

public import Proofs.BeeKEM.PPT.Frontier.LearnTape
public import Proofs.BeeKEM.PPT.Frontier.LearnBoth
public import Proofs.BeeKEM.PPT.Frontier.LearnGate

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

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

def parts (n : Nat) : Fin (n * (2*2)) ≃ Fin n × Fin 2 × Fin 2 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def direction (v : Fin 2) : Bool := decide (v.val = 1)

theorem direction_onto (v : Bool) : ∃ d, direction d = v := by
  cases v
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

def tableAt (S : Setup P bits) (flex : Bool) (X : Players P bits m q r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count (tape S m q r N) z))
    (i : Wide.Slot (q z)) (l : Fin (size N z)) : Mask (m z) (q z) :=
  let j := parts (N z) l
  choose (pos z) k i (shadow S flex X z k (label S m q r N z a).1 i
    (direction j.2.1) (draw S m q r N z a j.1)) (direction j.2.2)

def plan (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (N : Nat → Nat) :
    Moving.Plans m q (size N) (tape S m q r N) :=
  fun z k a i ↦ {
    policy j := Ranking.frozen (tableAt S flex X N z k a i j)
    test _ _ := false
  }

def found (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (n : Nat)
    (v : Fin ((2 ^ width S m q z)^n)) (x : Transcript (User (m z))) : Prop :=
  ∃ j : Fin n, ∃ bit kind : Bool, Online.Covers
    (choose (pos z) k i (shadow S flex X z k a i bit (finFunctionFinEquiv.symm v j)) kind)
    (pos z) k i x

def sampled (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (N : Nat → Nat) :
    Records.Criteria m q (tape S m q r N) :=
  fun z k u i x ↦
    let a := label S m q r N z u
    Every (Q := q z) (pos z) k x ∧ found S flex X z k a.1 i (N z) a.2 x

theorem explains (S : Setup P bits) (flex : Bool) (X : Players P bits m q r)
    (N : Nat → Nat) :
    Moving.Explains (gate m q) (plan S flex X N) (sampled S flex X N) := by
  intro z k _ _ a i x run hit
  rw [Moving.pass,gate_iff m q z k (toss a) i x run hit]
  apply and_congr_right
  intro _
  let E := parts (N z)
  constructor
  · rintro ⟨j,bit,kind,h⟩
    obtain ⟨b,rfl⟩ := direction_onto bit
    obtain ⟨c,rfl⟩ := direction_onto kind
    refine ⟨E.symm (j,b,c),?_⟩
    change Online.Covers (tableAt S flex X N z k a i (E.symm (j,b,c))) _ _ _ _
    unfold tableAt
    rw [show parts (N z) (E.symm (j,b,c)) = _ from E.apply_symm_apply _]
    exact h
  rintro ⟨l,h⟩
  exact ⟨(E l).1,direction (E l).2.1,direction (E l).2.2,h⟩

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
