module

public import Proofs.BeeKEM.PPT.Frontier.PartialQuiet
public import Proofs.BeeKEM.Security.SelectLevelsRedactZero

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

namespace Pieces

noncomputable def increments (q : Nat → Nat) (F : Curve m) : Residual.Amount :=
  fun z k ↦ ∑ d ∈ Finset.range (q z+1), ∑ i ∈ Finset.range (clipped q z k),
    step F z (clipped q z k) d i

theorem increments_small {F : Curve m} (pq : PolyBound q) (each : Disclosure.Single F q) :
    UniformSmall (magnitude (increments q F)) := by
  unfold increments
  simp only [Disclosure.telescope]
  exact (window_iff q _).mpr (Disclosure.Single.close pq each)

noncomputable def rawRestored (e j : Nat) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) : Curve m :=
  fun z k ↦ PublicKeys.rawValue (Varying.positive q) S q
    (EndClient.raw q (neg (scan m q (trialsBase j) e)) D k) z k

noncomputable def flexRestored (e j : Nat) (S : Setup P bits)
    (T : Tagged P bits m q σ r) : Curve m :=
  fun z k ↦ PublicKeys.flexValue (Varying.positive q) S
    (EndClient.flex (neg (scan m q (trialsBase j) e)) T k) z k

end Pieces

include b hk se

theorem FlexClient.restore_close (client : FlexClient (channel S W m) W T) (e j : Nat) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (increments q (flexRestored e j S T)) := by
  refine close_trans (client.miss_close b hk se e j) ?_
  have base := (client.filtered p (neg_fast (scan_fast p.size (base_time j) e))).quiet_small b hk se
  let C := EndClient.flex (neg (scan m q (trialsBase j) e)) T
  refine base.mono fun z k _ ↦ ?_
  have eq := PublicKeys.flex_exact (Varying.positive q) S (C (clipped q z k)) z (clipped q z k)
  rw [flex_missed e _ (Varying.positive q) S T z _ (clipped_le _ _ _)] at eq
  rw [Disclosure.telescope] at eq
  simp only [atRow,C] at eq
  simp only [magnitude, flexMiss, increments, Disclosure.telescope, atRow, flexRestored]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  apply congrArg abs
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))

include out

theorem RawClient.restore_close (client : RawClient (channel S W m) q D) (e j : Nat) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (increments q (rawRestored e j S D q)) := by
  refine close_trans (client.miss_close b hk se out e j) ?_
  have base := (client.filtered p (neg_fast (scan_fast p.size (base_time j) e))).quiet_small b hk se out
  let C := EndClient.raw q (neg (scan m q (trialsBase j) e)) D
  refine base.mono fun z k _ ↦ ?_
  have eq := PublicKeys.raw_exact (q := q) (Varying.positive q) S (C (clipped q z k)) z (clipped q z k)
  rw [raw_missed e _ (Varying.positive q) S D q z _ (clipped_le _ _ _)] at eq
  rw [Disclosure.telescope] at eq
  simp only [atRow,C] at eq
  simp only [magnitude, rawMiss, increments, Disclosure.telescope, atRow, rawRestored]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  apply congrArg abs
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
