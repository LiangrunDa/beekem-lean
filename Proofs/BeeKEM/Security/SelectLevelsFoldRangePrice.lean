module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeBoards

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

open Native.Pricing (Board)
open CountTests (Boards)

namespace Price

open ByRequest.Static.Shape (Counts tuple bill bill_eq)
open Finset

def under (q : Nat → Nat) (z k l : Nat) {n : Nat} (t : Transcript (User n)) :=
  Game.Accept k true t ∧ ∀ i : Slot (q z), Screen.Marked i.val t →
    Native.present (height q z) i t → Cuts.Full (Varying.positive q z) k i t ∧
      Cuts.price (Varying.positive q z) k i t ≤ l

def exactFee (q : Nat → Nat) (z k l : Nat) {n : Nat} (t : Transcript (User n)) :=
  under q z k l t ∧ ∀ j < l, ¬ under q z k j t

variable {n l j : Nat} {t : Transcript (User n)}

theorem mono (le : j ≤ l) (yes : under q z k j t) : under q z k l t :=
  ⟨yes.1,fun i mark pres ↦
    let h := yes.2 i mark pres
    ⟨h.1,h.2.trans le⟩⟩

theorem row (q : Nat → Nat) (z k l : Nat) (i : Slot (q z)) (t : Transcript (User n)) :
    Native.Pricing.Pass (Cuts.Rule.under n (q z) l) (Varying.positive q z) k i t ↔
      Cuts.Full (Varying.positive q z) k i t ∧ Cuts.price (Varying.positive q z) k i t ≤ l :=
  and_congr_right fun _ ↦ decide_eq_true_iff

theorem valid (n : Nat) (le : j ≤ l) :
    Valid q z k l (fun _ ↦ Cuts.Rule.under n (q z) j) := by
  intro t run yes i hit
  have h := yes i hit.2 (Native.present_of_hit run hit)
  exact ((row q z k j i t).mp h).2.trans le

theorem accepts_eq (n : Nat) :
    accepts q z k (fun _ ↦ Cuts.Rule.under n (q z) l) = under q z k l := by
  funext t
  simp only [accepts,Native.Pricing.All,row,under]

theorem realized (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    under q z k l t ↔ Game.Accept k true t ∧ ∀ i : Slot (q z), Screen.Marked i.val t →
      Cuts.Full (Varying.positive q z) k i t ∧ Cuts.price (Varying.positive q z) k i t ≤ l :=
  ⟨fun h ↦ ⟨h.1,fun i mark ↦ h.2 i mark (Native.present_of_hit run ⟨h.1,mark⟩)⟩,
    fun h ↦ ⟨h.1,fun i mark _ ↦ h.2 i mark⟩⟩

theorem zero : exactFee q z k 0 t ↔ under q z k 0 t :=
  ⟨And.left,fun h ↦ ⟨h,fun _ low ↦ (Nat.not_lt_zero _ low).elim⟩⟩

theorem step : exactFee q z k (l+1) t ↔ under q z k (l+1) t ∧ ¬ under q z k l t :=
  ⟨fun yes ↦ ⟨yes.1,yes.2 l (Nat.lt_succ_self _)⟩,
    fun h ↦ ⟨h.1,fun _ lt ok ↦ h.2 (mono (Nat.le_of_lt_succ lt) ok)⟩⟩

theorem unique (low : exactFee q z k l t) (other : exactFee q z k j t) : l = j :=
  le_antisymm (le_of_not_gt fun lt ↦ low.2 _ lt other.1)
    (le_of_not_gt fun lt ↦ other.2 _ lt low.1)

def possible (m q : Nat) : Finset Nat :=
  insert 0 ((univ : Finset (Counts m q)).image bill)

theorem required (fee : exactFee q z k l t) : l ∈ possible n (q z) := by
  cases l with
  | zero => exact mem_insert_self ..
  | succ l =>
    by_contra no
    apply (step.mp fee).2
    refine ⟨fee.1.1,?_⟩
    intro i mark pres
    obtain ⟨ok,le⟩ := fee.1.2 i mark pres
    refine ⟨ok,Nat.le_of_lt_succ (lt_of_le_of_ne le ?_)⟩
    intro eq
    apply no
    exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,(bill_eq _ _ _ _).trans eq⟩)

end Price

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
