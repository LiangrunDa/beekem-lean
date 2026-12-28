module

public import Proofs.BeeKEM.PPT.Frontier.NoticeError
public import Proofs.BeeKEM.PPT.Frontier.NoticeEarned

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Notice

open Phase.Private.Window
open Moving (size)

open Phase.Private (fix flexPlayer totalFlex)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)
open Layers (loss flexGain FlexBody)
open Levels.Family (cut scale_small)
open scoped ENNReal
variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

def admits (Y : Signal P q r s) (G : Moving.Plans m q L (Extra.width r s))
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (ids : Wide.Slot (q z) → (P z).PK) : Transcript (User (m z)) → Prop :=
  Moving.available G z k (Extra.join r s z (a,Y z k a i ids)) i

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev transform (S : Setup P bits) (m q : Nat → Nat) (z : Nat) :
    Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z) :=
  Derived.transform (S.enc z) (S.decode z)

noncomputable def accepted (S : Setup P bits) (Y : Signal P q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i : Wide.Slot (q z), diff
    (Adaptive.axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer (U (clipped q z k)) a.val z) i (S.S z)
      (fun x t ↦ Screen.Accept k i.val t ∧ admits Y G z k a i (Derived.tags x) t))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem compare (p : Inputs S W m q r) (hk : HKR S W) :
    Residual.Close (cut q (accepted S Y G U)) (cut q (earned S Y (Moving.auto G) U)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k hk ↦ ?_
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let j := clipped q z k
  have hp := clipped_pos q z hk
  have hc := clipped_le q z k
  exact difference (Y z j a i) (pos z) j i (flexPlayer (U (clipped q z j)) a.val z) (S.S z)
    (branch (Moving.auto G) z j a i) (S.K z) (S.e z) (transform S m q z)
    (Actor.tagged_limit (fix (U (clipped q z j)) a.val) z) (Nat.lt_succ_self _)
    (fun d ↦ (Moving.auto_sound G z j hp hc (Extra.join r s z (a,d)) i).1)
    (fun d ↦ Moving.available G z j (Extra.join r s z (a,d)) i)
    (fun d ↦ Moving.auto_iff G z j (Extra.join r s z (a,d)) i)

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
