module

public import Proofs.BeeKEM.PPT.Frontier.ScreenGap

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

open ScreenLog
variable {u : ScreenLog.Plan m r}

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem ScreenLog.flex_same (keeps : FlexKeeps S u T) (z k : Nat) (pos : 1 ≤ k) :
    totalFlex (Varying.positive q) S (ScreenLog.flex S u T (clipped q z k)) z k = totalFlex (Varying.positive q) S T z k := by
  rw [EndClient.flex_clip (Varying.positive q) S (ScreenLog.flex S u T (clipped q z k)),
    EndClient.flex_clip (Varying.positive q) S T,
    Disclosure.Reads.Many.flex_accept, Disclosure.Reads.Many.flex_accept]
  have eq := (keeps.stable (hh := Varying.positive q)).total (flex_implements S u T)
    (clipped_pos q z pos) (clipped_le q z k)
  unfold Disclosure.Reads.Many.flexGap
  exact eq

theorem ScreenLog.flex_loss (keeps : FlexKeeps S u T) (e j z k : Nat) (pos : 1 ≤ k) :
    flexMiss e j S (ScreenLog.flex S u T (clipped q z k)) z k =
    ScreenLog.loss e j (q := q) (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) u (flexPlayer T) z k :=
  (keeps.stable (hh := Varying.positive q)).score (flex_implements S u T)
    (clipped_pos q z pos) (clipped_le q z k) (fun z k t ↦ ¬ Covered q e j z k t)

theorem ScreenLog.raw_same (keeps : RawKeeps S q u D) (z k : Nat) (pos : 1 ≤ k) :
    totalRaw m q (Varying.height q) (Varying.positive q) S (ScreenLog.raw S q u D (clipped q z k)) z k = totalRaw m q (Varying.height q) (Varying.positive q) S D z k := by
  rw [EndClient.raw_clip (Varying.positive q) S (ScreenLog.raw S q u D (clipped q z k)) q,
    EndClient.raw_clip (Varying.positive q) S D q,
    Disclosure.Reads.Many.raw_accept, Disclosure.Reads.Many.raw_accept]
  have eq := (keeps.stable (hh := Varying.positive q)).total (raw_implements S q u D)
    (clipped_pos q z pos) (clipped_le q z k)
  unfold Disclosure.Reads.Many.rawGap
  exact eq

theorem ScreenLog.raw_loss (keeps : RawKeeps S q u D) (e j z k : Nat) (pos : 1 ≤ k) :
    rawMiss e j S (ScreenLog.raw S q u D (clipped q z k)) q z k =
    ScreenLog.loss e j (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged) u (fun j z _ ↦ rawPlayer q D j z) z k :=
  (keeps.stable (hh := Varying.positive q)).score (raw_implements S q u D)
    (clipped_pos q z pos) (clipped_le q z k) (fun z k t ↦ ¬ Covered q e j z k t)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
