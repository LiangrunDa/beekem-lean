module

public import Proofs.BeeKEM.PPT.Frontier.OmissionSwap
public import Proofs.BeeKEM.PPT.Frontier.OmissionOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Omission

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta high rest)

open Polar (Flags Fast sent)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

noncomputable def rated (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  (pool S T z k i j).filter fun l ↦ Screen.Accept k i.val (finish S m q z k i j l)

theorem layer_line (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z k : Nat) :
    layer S T e d z k =
      ∑ i, mean fun j ↦ ∑ l ∈ rated S T z k i j,
        ∑ D ∈ (range (q z+1)).powersetCard d,
          column (can (pos z) e k i (finish S m q z k i j l))
            (range (q z+1)) (weight S T z k i j l) D := by
  let R := range (q z+1)
  let L := R.powersetCard d
  let E := fun (i : Wide.Slot (q z)) (V : Finset Nat) (t : Transcript (User (m z))) ↦
    Screen.Accept k i.val t ∧ can (pos z) e k i t (R \ V)
  let f := fun a D V i b j ↦ if E i V (Polar.trace S T z k a i b j (R \ D))
    then (1 : ℝ) else 0
  refine Eq.trans ?_ ((swap L f).trans ?_)
  · dsimp only [layer,tally,delta,Polar.ballot,f,E,L,R]
  refine sum_congr rfl fun i _ ↦ congrArg mean (funext fun j ↦ ?_)
  rw [sum_comm (s := rated _ _ _ _ _ _)]
  refine sum_congr rfl fun D mem ↦ ?_
  refine Eq.trans ?_ (by_line (scene S m q z k i j) (starts S T z j) (S.fill z) R
    (Screen.Accept k i.val) (can (pos z) e k i) (fun _ h ↦ h.1.2)
    D (mem_powersetCard.mp mem).1)
  apply congrArg (fun x ↦ delta x D)
  funext V
  unfold cost
  apply congrArg diff
  funext b
  unfold Census.Board.avg
  apply congrArg mean
  funext a
  have stable (p : Prop) (v t : Decidable p) :
      @ite ℝ p v 1 0 = @ite ℝ p t 1 0 := by rw [Subsingleton.elim v t]
  exact stable _ _ _

theorem low_line (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z k : Nat) :
    low S T e d z k =
      ∑ i, mean fun j ↦ ∑ l ∈ rated S T z k i j,
        total (can (pos z) e k i (finish S m q z k i j l))
          (range (q z+1)) (weight S T z k i j l) d := by
  unfold low total
  simp_rw [layer_line]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Influence.mean_sets]
  exact congrArg mean (funext fun j ↦ sum_comm)

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
