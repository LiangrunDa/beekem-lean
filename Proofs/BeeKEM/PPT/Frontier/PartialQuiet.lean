module

public import Proofs.BeeKEM.PPT.Frontier.PartialBase
public import Proofs.BeeKEM.PPT.Frontier.PartialView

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

theorem FlexControl.quiet_small (client : FlexControl (channel S W m) W U) :
    UniformSmall (magnitude (fun z k ↦ PublicKeys.flexValue (Varying.positive q) S
      (U (clipped q z k)) z (clipped q z k) (Veil.quiet _))) := by
  have base := (client.view p).silent b hk se (by
    intro a j z ids
    rw [flexView, Disclosure.flex_player]
    exact Veil.never _)
  refine base.mono fun z k pos ↦ ?_
  simp only [magnitude, PPT.flex_value (hh := Varying.positive q) S
    (U (clipped q z k)) z k pos,le_refl]

include out

theorem RawControl.quiet_small (client : RawControl (channel S W m) q B) :
    UniformSmall (magnitude (fun z k ↦ PublicKeys.rawValue (Varying.positive q) S q
      (B (clipped q z k)) z (clipped q z k) (Veil.quiet _))) := by
  have base := (client.view p).silent b hk se out (by
    intro a j z ids
    rw [rawView, Disclosure.raw_player]
    exact Veil.never _)
  refine base.mono fun z k pos ↦ ?_
  simp only [magnitude, PPT.raw_value (hh := Varying.positive q) S q
    (B (clipped q z k)) z k pos,le_refl]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
