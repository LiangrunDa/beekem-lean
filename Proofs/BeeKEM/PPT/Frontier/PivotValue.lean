module

public import Proofs.BeeKEM.PPT.Frontier.PartialFinal
public import Proofs.BeeKEM.PPT.Frontier.PivotTraceBase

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

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Lottery.Retry (mean)
open Phase.Learning Phase.Learning.BatchFit.Prune

namespace Pieces

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (e j : Nat) (S : Setup P bits)

theorem flex_gate (T : Tagged P bits m q σ r) (z k d i : Nat) (le : k ≤ q z+2) :
    atRow (flexRestored e j S T) z k d i =
      mean fun a : Fin (Phase.Private.count r z) ↦ diff
        (gateRate (q := q) e (trialsBase j) (Varying.positive q) S z k
          (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T a.val z) d i) := by
  unfold atRow flexRestored PublicKeys.flexValue
  apply congrArg mean
  funext a
  rw [EndClient.flex_play, show clipped q z k = k from min_eq_left le]
  rfl

theorem raw_gate (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (z k d i : Nat) (le : k ≤ q z+2) :
    atRow (rawRestored e j S D q) z k d i =
      mean fun a : Fin (Phase.Private.count r z) ↦ diff
        (gateRate (q := q) e (trialsBase j) (Varying.positive q) S z k
          Data.unchanged (fun _ ↦ rawPlayer q D a.val z) d i) := by
  unfold atRow rawRestored PublicKeys.rawValue
  apply congrArg mean
  funext a
  rw [EndClient.raw_play, show clipped q z k = k from min_eq_left le]
  apply congrArg diff
  funext c
  unfold gateRate Phase.score Phase.Private.protocol Data.derivedEvent
  rw [Data.original]
  rfl

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
