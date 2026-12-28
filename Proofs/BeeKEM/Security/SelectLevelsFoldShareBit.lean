module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareDenied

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq

theorem flex_conflict (only : FlexTest hh S (CountTests.denied m q) r) (fast : FlexFast T) :
    UniformSmall (magnitude (fun z k ↦ Many.flexGap hh S T (conflict m q) z (clipped q z k))) := by
  rw [← excluded pm pq]
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.flexGap hh S T
    (Transfer.excluded (condition pm pq))))
  let Y := FinalTests.tagged (Transfer.gate (condition pm pq) pq) w.win T
  have low := only Y w (FinalTests.flex_fast pq fast _ w.pos)
    (Transfer.flex_yes pq (includes pm pq) w T)
  refine ⟨_,low,fun z k pos ↦ ?_⟩
  simp only [Y,magnitude,Transfer.flex_bit (hh := hh) (S := S) pq (includes pm pq)]
  exact high z k pos

theorem raw_conflict (only : RawTest hh S (CountTests.denied m q) r) (fast : RawFast q A) :
    UniformSmall (magnitude (fun z k ↦ Many.rawGap hh S A q (conflict m q) z (clipped q z k))) := by
  rw [← excluded pm pq]
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (Many.rawGap hh S A q
    (Transfer.excluded (condition pm pq))))
  let Y := FinalTests.original (Transfer.gate (condition pm pq) pq) w.win A
  have low := only Y w (FinalTests.raw_fast pq fast _ w.pos)
    (Transfer.raw_yes pq (includes pm pq) w A)
  refine ⟨_,low,fun z k pos ↦ ?_⟩
  simp only [Y,magnitude,Transfer.raw_bit (hh := hh) (S := S) pq (includes pm pq)]
  exact high z k pos

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
