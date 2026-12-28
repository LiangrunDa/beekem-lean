module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBlend
public import Proofs.BeeKEM.PPT.Frontier.GroupedFast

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

namespace Grouped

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
open Polar (delta)

open Polar (Flags Fast)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

def trace (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (c : Index) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (B : Finset Nat) : Transcript (User (m z)) :=
  (Census.scene S m q z k i j).play b (Redact.adapt (S.fill z) (mask c k B)
    0 (Census.starts S T z j a))

abbrev sent (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (c : Index) (I J : Flags r) :=
  ScreenLog.flex S (plan m r c I) (ghost S c J T)

theorem visible (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (c : Index) (I J : Flags r)
    (z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (count r z)) (sub : J z a ⊆ I z a)
    (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z) :
    Polar.Aligns (mask (M := m z) c k (I z a)) k
      (Training.actual S true (flexActors (sent S T c I J)) z k a i b j)
      (trace S T z k c a i b j (J z a)) := by
  let D := generate (m z) (q z) _ (pos z) (S.K z) (S.e z)
  let x := Census.sample S m q z j
  let g := Derived.tags x
  let v := Position.extend (side S m q z j).1.1.2 (S.pad z)
  have eq := Polar.align D (transform S m q z) k (flexPlayer (ghost S c J T) a.val z g)
    (S.fill z) (mask c k (I z a)) x (FlexEnd.At.cut i b) v
  rw [blend S T c I J z k a sub g] at eq
  have clip : clipped q z k = k := min_eq_left hi
  unfold Training.actual Training.observed flexActors sent
  rw [clip,ScreenLog.flex_play,ScreenLog.current lo hi]
  simp only [Screen.view,Data.derivedView,Public.Inputs.tree,Before.eval,id_eq] at eq ⊢
  exact eq

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
