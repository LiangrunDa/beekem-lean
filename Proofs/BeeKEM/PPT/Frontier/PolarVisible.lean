module

public import Proofs.BeeKEM.PPT.Frontier.PolarMatch
public import Proofs.BeeKEM.PPT.Frontier.PolarBlend
public import Proofs.BeeKEM.PPT.Frontier.PolarWhole
public import Proofs.BeeKEM.PPT.Frontier.PolarFast
public import Proofs.BeeKEM.PPT.Frontier.PolarClient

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

namespace Polar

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

variable {I J : Flags r}

def trace (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z)
    (B : Finset Nat) : Transcript (User (m z)) :=
  (Census.scene S m q z k i j).play b (Redact.adapt (S.fill z) (mask (User (m z)) k B)
    0 (Census.starts S T z j a))

theorem trace_range (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z) :
    trace S T z k a i b j (Finset.range (q z+1)) =
      Training.actual S true (flexActors (fun _ ↦ T)) z k a i b j :=
  (whole S T z k i j a b).trans (Census.scene_play S T z k i j a b)

abbrev sent (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (I J : Flags r) :=
  ScreenLog.flex S (plan m r I) (ghost S J T)

theorem sent_control (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T)
    (hI : Fast r I) (hJ : Fast r J) :
    FlexControl (channel S W m) W (sent S T I J) :=
  (ghost_client p client hJ).screen p (hI.screen p)

theorem visible (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (I J : Flags r)
    (z k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (count r z)) (sub : J z a ⊆ I z a)
    (i : Wide.Slot (q z)) (b : Bool) (j : Draws S m q z) :
    Aligns (mask (User (m z)) k (I z a)) k
      (Training.actual S true (flexActors (sent S T I J)) z k a i b j)
      (trace S T z k a i b j (J z a)) := by
  let D := generate (m z) (q z) _ (pos z) (S.K z) (S.e z)
  let x := Census.sample S m q z j
  let g := Derived.tags x
  let v := Position.extend (side S m q z j).1.1.2 (S.pad z)
  have eq := align D (transform S m q z) k (flexPlayer (ghost S J T) a.val z g)
    (S.fill z) (mask (User (m z)) k (I z a)) x (FlexEnd.At.cut i b) v
  rw [blend S T I J z k a sub g] at eq
  have clip : clipped q z k = k := min_eq_left hi
  unfold Training.actual Training.observed flexActors sent
  rw [clip,ScreenLog.flex_play,ScreenLog.current lo hi]
  simp only [Screen.view,Data.derivedView,Public.Inputs.tree,Before.eval,id_eq] at eq ⊢
  exact eq

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
