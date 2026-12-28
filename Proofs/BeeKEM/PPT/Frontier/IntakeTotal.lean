module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSheet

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

namespace Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

def label (s : Nat → Nat) (v z : Nat) : Fin (2 ^ s z) :=
  ⟨v % (2 ^ s z),Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem label_val (s : Nat → Nat) (z : Nat) (d : Fin (2 ^ s z)) :
    label s d.val z = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)

def family (Y : Signal P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (S : Setup P bits) (U : Nat → Phase.Private.Tagged P bits m q σ r) (v : Nat) :=
  tests Y G S U (label s v)

open Layers (flexGain)
open Residual (Amount)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def total {l : Nat → Nat} (s : Nat → Nat) (S : Setup P bits)
    (D : Nat → FlexSheets P bits m q h l) : Amount :=
  fun z k ↦ ∑ d : Fin (2 ^ s z), flexGain S (D d.val) z k

noncomputable def earned (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ Lottery.Retry.mean fun a ↦ ∑ i, diff (axis (Y z k a i) (pos z) k i
    (Phase.Private.flexPlayer (U (Oracle.RandomBits.clipped q z k)) a.val z)
    (S.S z) (Notice.branch G z k a i) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)))

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
