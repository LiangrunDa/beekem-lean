module

public import Proofs.BeeKEM.PPT.Frontier.NoticeSheet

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

section
variable {P : Suite} {n m q h L : Nat} {I : Type}
    (f : (Wide.Slot q → P.PK) → I) (G : I → Listing m q L)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i : Wide.Slot q)
    (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

noncomputable def value (r : Fin (L*(h+1))) (j : Wide.Slot q) (b : Bool) : ℝ :=
  gap f (fun d ↦ ((G d).expand h).policy r) (depth h r)
    (fun d ↦ ((G d).expand h).test r) hh fill k pad i j b A enc S

noncomputable def payout : ℝ :=
  ∑ r, ∑ j : Fin (i.val+1), diff (value f G hh fill k pad i A enc S r (Fin.castLE i.isLt j))

end

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

open Layers (loss flexGain)
open Phase.Private (flexPlayer)
open Lottery.Retry (mean)

theorem average (Y : Signal P q r s) (G : Moving.Plans m q L (Extra.width r s))
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat) :
    (mean fun a : Fin (Phase.Private.count r z) ↦
      ∑ i, payout (Y z k a i) (branch G z k a i) (hh z) (S.fill z) k (S.pad z) i
        (flexPlayer T a.val z) (S.enc z) (S.S z)) =
      (loss (q z) (size L h z) (h z) : ℝ) * flexGain S (plan Y G hh S T) z k := by
  let D := plan Y G hh S T z k
  let w := Plain.supply (S.S z) (bits z) (m z) (q z) (h z)
  let μ := Flex.tapes w (bits z) (h z) (Wide.count (m z) (q z) (h z))
  let f := fun (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) ↦
    value (Y z k a i) (branch G z k a i) (hh z) (S.fill z) k (S.pad z) i
      (flexPlayer T a.val z) (S.enc z) (S.S z)
  exact Layers.average (Phase.Private.positive r z) f _ (Trials.pair D.keys
    (Batch.hkr μ) D.cipher (Batch.cpa μ))

theorem point (S : Setup P bits) (z k : Nat) :
    flexGain S (tests Y G S U) z k =
      flexGain S (plan Y G pos S (U (Oracle.RandomBits.clipped q z k))) z k := by
  simp only [Layers.flexGain, Layers.flexKeys, Layers.flexCipher, tests]

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
