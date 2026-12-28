module

public import Proofs.BeeKEM.PPT.Frontier.BeforeActual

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

namespace Before

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

open Classical

def limited (m q r : Nat → Nat) (e : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t → (extra (q z) k t).card ≤ e

theorem count_bound (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (lo : 1 ≤ k) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (c : Draws S m q z) (e : Nat)
    (le : ∀ v, Screen.Accept k i.val (Pilot.view S T z k a i b v) →
      limited m q r e z k a i (Pilot.view S T z k a i b v)) :
    (Pilot.support S T z k a i b c).card ≤ Neighborhood.size (m z) (q z) e := by
  let w := side S m q z c
  let start := visit (q z) (early (Pilot.view S T z k a i b w))
  have sz : Neighborhood.size (m z) (q z) e =
      (Fintype.card (Neighborhood.Coord (m z) (q z)) + 1)^e := by
    simp only [Neighborhood.size,Neighborhood.radix,Neighborhood.Coord,Wide.User,Wide.Slot,
      Fintype.card_sum,Fintype.card_fin]
  rw [sz]
  refine family_card _ start e ofRevealed ?_
  intro F mem
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
  let y := side S m q z x
  let v := Pilot.combine w y
  have good : Pilot.Good S T z k a i b v := (Finset.mem_filter.mp hx).2
  let t := Pilot.view S T z k a i b v
  refine ⟨extra (q z) k t,le v good.2.2.1 good.2.2.2,?_⟩
  have eq : start = visit (q z) (early t) := congrArg (visit (q z)) (fixed S T z k a i b w y).symm
  rw [eq,(decompose (real S T z k a i b v) lo).1]
  exact mask t k _

theorem packed (pm : PolyBound m) (pq : PolyBound q) {e : Nat}
    (ok : After.OnAccept S T (limited m q r e)) : Pilot.Packed S T := by
  have little : PolyBound (fun z ↦ Neighborhood.size (m z) (q z) e) :=
    Phase.Learning.BatchFit.Many.Meter.pow_poly
      (((pm.add (.const 1)).add (pq.add (.const 1))).add (.const 1)) e
  refine Pilot.packed_of_poly little ?_
  filter_upwards [on_view ok] with z hz
  intro k lo hi a i b c
  exact count_bound S T z k lo a i b c e (hz k lo hi a i b)

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
