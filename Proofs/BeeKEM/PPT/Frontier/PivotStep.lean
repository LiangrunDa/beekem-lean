module

public import Proofs.BeeKEM.PPT.Frontier.PivotTrace
public import Proofs.BeeKEM.PPT.Frontier.PivotValue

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

variable (e j : Nat) (S : Setup P bits)

noncomputable def seenChange (q : Nat → Nat) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z)) (d i : Nat) :=
  let value := seenMiss (q := q) e (trialsBase j) (Varying.positive q) S z k f A d i
  diff (value (i+1)) - diff (value i)

theorem seen_change (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ ids, Game.QueryBound (A ids) (q z+1)) (d i : Nat) :
    diff (gateRate e (trialsBase j) (Varying.positive q) S z k f A d (i+1)) -
      diff (gateRate e (trialsBase j) (Varying.positive q) S z k f A d i) =
      seenChange e j S q z k f A d i := by
  have yes := pivot_rate e (trialsBase j) (Varying.positive q) S z k f A lim d i
  unfold seenChange diff
  exact (sub_sub_sub_comm _ _ _ _).trans
    ((congrArg₂ (· - ·) (yes true) (yes false)).trans (sub_sub_sub_comm _ _ _ _))

theorem flex_seen (T : Tagged P bits m q σ r) (z k d i : Nat) (le : k ≤ q z+2) :
    step (flexRestored e j S T) z k d i =
      mean fun a : Fin (Phase.Private.count r z) ↦
        seenChange e j S q z k (Derived.transform (S.enc z) (S.decode z))
          (flexPlayer T a.val z) d i := by
  rw [Disclosure.step, flex_gate _ _ _ _ _ _ _ _ le, flex_gate _ _ _ _ _ _ _ _ le, Filtered.mean_subtract]
  exact congrArg mean (funext fun a ↦ seen_change e j S z k _ _
    (Actor.tagged_limit (fix T a.val) z) d i)

theorem raw_seen (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (z k d i : Nat) (le : k ≤ q z+2) :
    step (rawRestored e j S D q) z k d i =
      mean fun a : Fin (Phase.Private.count r z) ↦
        seenChange e j S q z k Data.unchanged (fun _ ↦ rawPlayer q D a.val z) d i := by
  rw [Disclosure.step, raw_gate _ _ _ _ _ _ _ _ _ le, raw_gate _ _ _ _ _ _ _ _ _ le, Filtered.mean_subtract]
  exact congrArg mean (funext fun a ↦ seen_change (q := q) e j S z k Data.unchanged
    (fun _ ↦ rawPlayer q D a.val z) (fun _ ↦ Actor.originals_limit q (fix D a.val) z) d i)

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
