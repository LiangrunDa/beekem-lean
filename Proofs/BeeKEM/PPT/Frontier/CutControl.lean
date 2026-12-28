module

public import Proofs.BeeKEM.PPT.Frontier.PartialFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

include b hk se

theorem FlexControl.miss_close (client : FlexControl (channel S W m) W U) (e j : Nat) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (fun z k ↦ flexMiss e j S (U (clipped q z k)) z k) := by
  let F := scan m q (trialsBase j) e
  have inside := (client.filtered p (scan_fast p.size (base_time j) e)).pieces
    (e := e) b hk se (base_pos j) (base_time j) (by
      rw [flex_filter]
      exact Pieces.filtered e _ (fun a j ↦ Actor.tagged_limit (fix (U a) j)))
  refine inside.mono fun z k _ ↦ ?_
  let a := clipped q z k
  have last : totalFlex (Varying.positive q) S
      (EndClient.flex (neg F) (U a) a) z k = flexMiss e j S (U a) z k := by
    rw [EndClient.flex_clip (Varying.positive q) S (EndClient.flex (neg F) (U a) a)]
    exact flex_missed e _ (Varying.positive q) S (U a) z _ (clipped_le _ _ _)
  simp only [magnitude]
  rw [flex_partition (Varying.positive q) S (U a) F, last, add_sub_cancel_right]

include out

theorem RawControl.miss_close (client : RawControl (channel S W m) q B) (e j : Nat) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (B (clipped q z k)) z k)
      (fun z k ↦ rawMiss e j S (B (clipped q z k)) q z k) := by
  let F := scan m q (trialsBase j) e
  have inside := (client.filtered p (scan_fast p.size (base_time j) e)).pieces
    (e := e) b hk se out (base_pos j) (base_time j) (by
      rw [raw_filter]
      exact Pieces.filtered e _ (fun a j z _ ↦ Actor.originals_limit q (fix (B a) j) z))
  refine inside.mono fun z k _ ↦ ?_
  let a := clipped q z k
  have last : totalRaw m q (Varying.height q) (Varying.positive q) S
      (EndClient.raw q (neg F) (B a) a) z k = rawMiss e j S (B a) q z k := by
    rw [EndClient.raw_clip (Varying.positive q) S (EndClient.raw q (neg F) (B a) a)]
    exact raw_missed e _ (Varying.positive q) S (B a) q z _ (clipped_le _ _ _)
  simp only [magnitude]
  rw [raw_partition (Varying.positive q) S (B a) q F, last, add_sub_cancel_right]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
