module

public import Proofs.BeeKEM.PPT.Frontier.LearnMean
public import Proofs.BeeKEM.PPT.Frontier.LearnOne
public import Proofs.BeeKEM.PPT.Frontier.LearnPrecision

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

open scoped ENNReal
open Oracle.RandomBits (clipped_pos clipped_le)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable def residual (S : Setup P bits) (flex : Bool) (X : Players P bits m q r)
    (N : Nat → Nat) : Residual.Amount := fun z u ↦
  let k := clipped q z u
  mean fun a : Fin (Phase.Private.count r z) ↦ ∑ i : Wide.Slot (q z),
    mean fun v : Fin ((2 ^ width S m q z)^(N z)) ↦
      diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z)
        k (X z k a) i (S.S z) (fun x ↦ Every (Q := q z) (pos z) k x ∧
          found S flex X z k a i (N z) v x))

noncomputable def unfilled (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) :
    Residual.Amount := fun z u ↦
  let k := clipped q z u
  mean fun a ↦ diff (Groups.originalRate (pos z) (S.K z) (S.e z) (mode S flex m q z)
    k (X z k a) (S.S z) (fun _ ↦ invalid m q z k))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in
theorem residual_eq (S : Setup P bits) (flex : Bool) (X : Players P bits m q r)
    (N : Nat → Nat) (Y : Players P bits m q (tape S m q r N))
    (agree : ∀ z k a v, Y z (clipped q z k) (Extra.join r (extra S m q N) z (a,v)) = X z k a) :
    Family.cut q (Moving.excluded S (mode S flex m q) Y (sampled S flex X N)) =
      residual S flex X N := by
  funext z k
  dsimp only [Family.cut,Moving.excluded]
  rw [EndClient.clip_twice]
  let V : Players P bits m q (tape S m q r N) := fun y u ↦ Y y (clipped q y u)
  have val := sample_loss S flex X N V agree z (clipped q z k)
  dsimp only [Records.loss,V] at val
  rw [EndClient.clip_twice] at val
  exact val

theorem estimate {L : Nat} (lim : Bounded X) (N : Nat → Nat)
    (pack : ∀ a i b, PackedAt S flex X z (clipped q z k) a i b L) :
    ENNReal.ofReal |residual S flex X N z k - unfilled S flex X z k| ≤
      (↑(q z + 1 : Nat) : ℝ≥0∞) *
      (ENNReal.ofReal ((L : ℝ) / ((N z : ℝ) + 1)) +
        ENNReal.ofReal ((L : ℝ) / ((N z : ℝ) + 1))) := by
  let j := clipped q z k
  have eq := congrFun (congrFun (collect S (mode S flex m q) (fun y ↦ X y j)
    (fun y ↦ lim y j)) z) j
  dsimp only [residual,unfilled]
  rw [← eq]
  apply Records.mean_bound (Phase.Private.positive r z)
  exact fun a i ↦ (one_bound (N z) lim (pack a i)).trans (le_add_right le_rfl)

theorem train_close {x : Residual.Amount} (pq : PolyBound q) (lim : Bounded X)
    (pack : Packed S flex X)
    (step : ∀ e, Residual.Close x (residual S flex X (FairRows.trialsBase e))) :
    Residual.Close x (unfilled S flex X) := by
  obtain ⟨b,pack⟩ := pack
  refine converge pq fun a ↦ ⟨b,_,step (a+b),?_⟩
  filter_upwards [pack] with z ok
  intro k low
  have bound := estimate (k := k) lim (FairRows.trialsBase (a+b))
    (ok _ (clipped_pos q z low) (clipped_le q z k))
  simpa only [FairRows.trialsBase,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using bound

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
