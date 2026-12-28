module

public import Proofs.BeeKEM.PPT.Frontier.LearnKit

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

variable {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

def flexActors (U : Nat → Tagged P bits m q σ r) : Players P bits m q r :=
  fun z k a ↦ flexPlayer (U (clipped q z k)) a.val z

def rawActors (q : Nat → Nat) (B : Nat → Phase.Private.Original P bits m σ r) :
    Players P bits m q r :=
  fun z k a _ ↦ rawPlayer q (B (clipped q z k)) a.val z

theorem raw_train (b : Boxes p) (client : RawControl (channel S W m) q B) :
    Nonempty (Trains S false (rawActors q B)) := by
  obtain ⟨f,time,val⟩ := raw_run b client
  refine ⟨query p false f,query_time p false time,?_⟩
  intro t bit j
  rw [query_value]
  let s := side S m q t.z j
  obtain ⟨vs,us,eq⟩ := raw_view p t.z t.i s
  rw [eq]
  have seen := val (sit t bit) (pool s.1.1.1) s vs us (blank (m t.z) (q t.z))
  refine seen.trans ?_
  dsimp only [sit]
  exact congrArg (reportCode (q t.z))
    (stage (pos t.z) (flavor S false t.z) (S.fill t.z) t.k
      (rawActors q B t.z t.k t.a) (S.pad t.z) t.i t.i bit s vs us)

theorem flex_train (b : Boxes p) (client : FlexControl (channel S W m) W U) :
    Nonempty (Trains S true (flexActors U)) := by
  obtain ⟨f,time,val⟩ := flex_run b client
  refine ⟨query p true f,query_time p true time,?_⟩
  intro t bit j
  rw [query_value]
  let s := side S m q t.z j
  obtain ⟨vs,us,eq⟩ := flex_view p t.z t.i s
  rw [eq]
  have seen := val (sit t bit) (pool s.1.1.1) s (Derived.tags s.1.1.1 t.i) vs us
    (blank (m t.z) (q t.z))
  refine seen.trans ?_
  dsimp only [sit]
  erw [Function.update_eq_self]
  exact congrArg (reportCode (q t.z))
    (stage (pos t.z) (flavor S true t.z) (S.fill t.z) t.k
      (flexActors U t.z t.k t.a) (S.pad t.z) t.i t.i bit s vs (S.enc t.z ∘ us))

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
