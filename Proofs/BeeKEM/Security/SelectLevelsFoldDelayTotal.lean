module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayFamily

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

theorem flex_before (yes : FlexRoom d T) : Target.FlexBefore d (tagged d T) := by
  intro z j ids
  rw [flex_player yes]
  exact Delay.before (yes z j ids)

theorem raw_before (yes : RawRoom d A) : Target.RawBefore d (original d A) := by
  intro z j
  rw [raw_player yes]
  exact Delay.before (yes z j)

theorem flex_ordered (yes : FlexRoom d T) (ord : Flex p T) : Flex p (tagged d T) := by
  intro z j ids
  rw [flex_player yes]
  exact Delay.ordered (ord z j ids) _

theorem raw_ordered (yes : RawRoom d A) (ord : Raw p q A) : Raw p q (original d A) := by
  intro z j
  rw [raw_player yes]
  exact Delay.ordered (ord z j) _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_total (yes : FlexRoom d T) (z k : Nat) :
    totalFlex hh S (tagged d T) z k = totalFlex hh S T z k := by
  rw [totalFlex,one_tape,Residual.flexTotal,totalFlex,one_tape,Residual.flexTotal,flex_player yes]
  exact congrArg diff (Delay.flex_rate _ _ _ _ _ _ (flexPlayer T 0 z) k _)

theorem raw_total (yes : RawRoom d A) (z k : Nat) :
    totalRaw m q h hh S (original d A) z k = totalRaw m q h hh S A z k := by
  rw [totalRaw,one_tape,Residual.rawTotal,totalRaw,one_tape,Residual.rawTotal,raw_player yes]
  exact congrArg diff (Delay.raw_rate (q := q z) _ _ _ _ (rawPlayer q A 0 z) k _)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
