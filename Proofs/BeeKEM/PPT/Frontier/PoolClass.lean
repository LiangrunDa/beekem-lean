module

public import Proofs.BeeKEM.PPT.Frontier.PoolSupport
public import Proofs.BeeKEM.PPT.Frontier.PoolGate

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

structure Classifier (d : Nat → Nat) where
  size : ComputableInPolyTime d encUnary encUnary
  run : Layers.Card × Word → Nat
  time : ComputableInPolyTime run (encProd Layers.cardEncoding encBits) encUnary

def single : Classifier (fun _ ↦ 0) := ⟨.const 0,fun _ ↦ 0,.const 0⟩

abbrev count (d : Nat → Nat) (z : Nat) := (d z+1)*2

def parts (d : Nat → Nat) (z : Nat) : Fin (count d z) ≃ Fin (d z+1) × Fin 2 :=
  finProdFinEquiv.symm

def group (C : Classifier d) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (x : Transcript (User (m z))) : Fin (d z+1) :=
  ⟨C.run ((((z,k),toss a),i.val),reportCode (q z) x) % (d z+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def Share (C : Classifier d) (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a i bit x y,
    Good S flex X z k a i bit x → Good S flex X z k a i bit y →
    let t := actual S flex X z k a i bit
    group C z k a i (t x) = group C z k a i (t y) →
    (TracePlan.required (pos z) i (t y)).leaves.OutsideWallet (t x).log k

def empty (M Q : Nat) : Mask M Q := ⟨fun _ ↦ false,fun _ ↦ false⟩

theorem empty_safe {M Q : Nat} (k : Nat) (x : Transcript (User M)) :
    (empty M Q).OutsideWallet x.log k :=
  (allowed_safe Q k x).down (fun _ h ↦ Bool.noConfusion h) (fun _ h ↦ Bool.noConfusion h)

open Classical in
noncomputable def signal (C : Classifier d) (S : Setup P bits) (flex : Bool)
    (X : Players P bits m q r) : Signals S m q r (count d) :=
  fun z k a i l j ↦
    let bit := direction (parts d z l).2
    let x := actual S flex X z k a i bit j
    if Good S flex X z k a i bit j ∧ (parts d z l).1 = group C z k a i x then
      (TracePlan.required (pos z) i x).leaves
    else empty (m z) (q z)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

variable {C : Classifier d}

theorem shared (cert : Share C S flex X) : Supports (signal C S flex X) flex X := by
  filter_upwards [cert] with z together
  intro k low high a i bit j good
  obtain ⟨b,rfl⟩ := direction_onto bit
  let t := actual S flex X z k a i (direction b)
  let idx := group C z k a i (t j)
  let l := (parts d z).symm (idx,b)
  have val : parts d z l = (idx,b) := (parts d z).apply_symm_apply _
  refine ⟨l,?_,?_⟩
  · simp only [signal,val,good,idx,t,and_self,ite_true]
    exact ⟨fun _ ↦ id,fun _ ↦ id⟩
  intro y
  simp only [signal,val]
  split
  · rename_i hit
    simp only [val] at hit ⊢
    exact together k low high a i _ j y good hit.1 hit.2
  exact empty_safe k (t j)

end Training.Pool

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
