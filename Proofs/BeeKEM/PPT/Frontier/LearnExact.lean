module

public import Proofs.BeeKEM.PPT.Frontier.LearnControl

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

def Filled (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) : Prop :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a i bit j,
    let x := actual S flex X z k a i bit j
    Screen.Accept k i.val x → Every (Q := q z) (pos z) k x

open scoped ENNReal
open Oracle.RandomBits (clipped_pos clipped_le)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem unfilled_zero (lim : Bounded X) (ready : Filled S flex X) :
    UniformSmall (Residual.magnitude (unfilled S flex X)) := by
  obtain ⟨n,ready⟩ := Filter.eventually_atTop.mp ready
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨n,fun z large k low ↦ ?_⟩
  let l := clipped q z k
  have valid := ready z large l (clipped_pos q z low) (clipped_le q z k)
  have miss (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool) :
      Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z) l (X z l a) i
        (S.S z) (Every (Q := q z) (pos z) l) bit = 0 := by
    rw [miss_mean]
    have never (j : Draws S m q z) :
        ¬ (Screen.Accept l i.val (actual S flex X z l a i bit j) ∧
          ¬ Every (Q := q z) (pos z) l (actual S flex X z l a i bit j)) :=
      fun h ↦ h.2 (valid a i bit j h.1)
    simp only [never,ite_false,mean,Finset.sum_const_zero,zero_div]
  have val : unfilled S flex X z k = 0 := by
    have eq := congrFun (congrFun (collect S (mode S flex m q) (fun y ↦ X y l)
      (fun y ↦ lim y l)) z) l
    dsimp only [unfilled]
    rw [← eq]
    simp only [Records.loss,complete,diff,miss,sub_self,Finset.sum_const_zero,mean,zero_div]
  simp only [Residual.magnitude,val,abs_zero,ENNReal.ofReal_zero,mul_zero,zero_le_one]

theorem finish {x : Residual.Amount} (pq : PolyBound q) (lim : Bounded X)
    (pack : Packed S flex X) (ready : Filled S flex X)
    (step : ∀ e, Residual.Close x (residual S flex X (FairRows.trialsBase e))) :
    UniformSmall (Residual.magnitude x) :=
  (train_close pq lim pack step).iff_small.mpr (unfilled_zero lim ready)

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
