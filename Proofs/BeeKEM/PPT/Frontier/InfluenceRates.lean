module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceSwap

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

namespace Influence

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

def due (m q : Nat → Nat) (d z k : Nat) (i : Wide.Slot (q z))
    (W : Finset Nat) (t : Transcript (User (m z))) : Prop :=
  Screen.Accept k i.val t ∧ (W.card ≤ d → ¬ high m q z k W i t)

noncomputable def pool (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  lines (scene S m q z k i j) (starts S T z j) (S.fill z) (range (q z+1))

noncomputable def term (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  fee (scene S m q z k i j) (starts S T z j) (S.fill z)
    (range (q z+1)) (due m q d z k i)

theorem collect (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z k : Nat) :
    rest S T d z k =
    let w := clipped q z k
    ∑ i, mean fun j ↦ ∑ l ∈ pool S T z w i j, term S T d z w i j l := by
  let w := clipped q z k
  let f := fun a W J (i : Wide.Slot (q z)) b j ↦
    if due m q d z w i W (Polar.trace S T z w a i b j J) then (1 : ℝ) else 0
  refine Eq.trans ?_ ((swap (range (q z+1)) f).trans ?_)
  · dsimp only [Polar.rest,Levels.Family.cut,Polar.leftover,delta,Polar.ballot,f,w]
    refine congrArg mean (funext fun a ↦ sum_congr rfl fun W _ ↦ sum_congr rfl fun J _ ↦
      congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ (W.card - J.card) * x) ?_)
    apply sum_congr rfl
    intro i _
    apply congrArg diff
    funext b
    apply congrArg mean
    funext j
    dsimp only [due]
    have stable (p : Prop) (v t : Decidable p) :
        @ite ℝ p v 1 0 = @ite ℝ p t 1 0 := by rw [Subsingleton.elim v t]
    exact stable _ _ _
  refine sum_congr rfl fun i _ ↦ congrArg mean (funext fun j ↦ ?_)
  exact by_line (scene S m q z w i j) (starts S T z j) (S.fill z)
    (range (q z+1)) (due m q d z w i) (fun _ _ yes ↦ yes.1.1.2)

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
