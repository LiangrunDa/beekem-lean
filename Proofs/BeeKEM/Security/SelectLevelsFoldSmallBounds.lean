module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSmallLogs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Small

open Finset
open TracePlan (chosen required roster members LocalPeers)
open Transfer.Output (Sub never)
open Shape (witness High Curve)

def upper (m q : Nat → Nat) (z : Nat) :=
  if m z ≤ 1 then q z+1 else CountTests.limit q z

def wide (J : Shape.Curve m q) : Many.Test m q := fun z k i t ↦
  witness J z k i t ∧ 2 ≤ m z ∧ 3 ≤ (TracePlan.people i t).card ∧
    ¬ localPair i t ∧ q z+1 < CountTests.limit q z

variable {J : Shape.Curve m q} {i : Slot (q z)} {t : Transcript (User (m z))}

theorem eventual (large : High J) (poly : PolyBound L) :
    ∃ N, ∀ ⦃z k⦄, N ≤ z → ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
      witness J z k i t → L z < Cuts.price (Varying.positive q z) k i t := by
  obtain ⟨a,l,low⟩ := poly
  obtain ⟨r,high⟩ := large a
  refine ⟨max l r,fun z _ hz _ _ yes ↦ ?_⟩
  have big := high z (max_le_iff.mp hz).2 _ yes.2.2.symm
  rw [Shape.bill_eq] at big
  exact (low z (max_le_iff.mp hz).1).trans_lt big

theorem price_limit (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k i.val t) (yes : witness J z k i t) :
    Cuts.price (Varying.positive q z) k i t ≤ CountTests.limit q z :=
  Native.Pricing.price_le ((Cuts.total_le run hit yes.2.1).trans (Density.touched_bound run hit))

theorem widen (pq : PolyBound q) (large : High J) : Sub (witness J) (wide J) := by
  obtain ⟨N,late⟩ := eventual large (pq.add (PolyBound.const 1))
  refine ⟨N,fun _ _ hz _ _ _ _ run hit yes ↦ ?_⟩
  have big := late hz yes
  have many := fun small ↦ big.not_ge (bill run hit small yes.2.1)
  exact ⟨yes,lt_of_not_ge fun duo ↦ many (local_of_duo run hit duo),
    lt_of_not_ge fun pair ↦ many (local_of_people run hit pair),
    many,big.trans_le (price_limit run hit yes)⟩

theorem off (few : PolyBound (upper m q)) (large : High J) :
    Sub (witness J) (never m q) := by
  obtain ⟨N,late⟩ := eventual large few
  refine ⟨N,fun z _ hz _ _ _ _ run hit yes ↦ (late hz yes).not_ge ?_⟩
  unfold upper
  split
  · rename_i small
    exact bill run hit (local_of_duo run hit small) yes.2.1
  exact price_limit run hit yes

theorem bounded (pq : PolyBound q) (few : ∃ l, ∀ z ≥ l, m z ≤ 1) : PolyBound (upper m q) := by
  obtain ⟨l,small⟩ := few
  obtain ⟨a,N,le⟩ := pq.add (PolyBound.const 1)
  refine ⟨a,max l N,fun z hz ↦ ?_⟩
  rw [upper,ite_eq_left (small z (max_le_iff.mp hz).1)]
  exact le z (max_le_iff.mp hz).2

theorem duo (few : ∃ l, ∀ z ≥ l, m z ≤ 1) (j : Conflict.Choice m q) :
    Sub (Conflict.first j) (pair q (partner j)) := by
  obtain ⟨l,small⟩ := few
  exact ⟨l,fun z _ hz _ _ _ _ run hit bad ↦
    reported run hit (local_of_duo run hit (small z hz)) bad⟩

theorem solo (few : ∃ l, ∀ z ≥ l, m z = 0) (b : ∀ z, User (m z)) :
    Sub (pair q b) (never m q) := by
  obtain ⟨l,one⟩ := few
  refine ⟨l,fun z _ hz _ _ _ _ _ _ yes ↦ ?_⟩
  have two := distinct yes
  rw [one z hz] at two
  contradiction

end Small

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
