module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudEndpoint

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

open Cutoff (vote)
variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem FlexYes.rate (yes : FlexYes hh S s u T) (z : Nat) :
    totalFlex hh S T z (s.win z) = flexGap hh S T (vote m) z (s.win z) := by
  rw [flex_accept hh S T]
  unfold flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ congrArg diff (funext fun bit ↦ ?_))
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  ext ω
  exact ⟨fun hit ↦ hit.2,fun guess ↦ by
    obtain ⟨_,hit,_⟩ := yes z j bit ω guess
    exact hit.1⟩

theorem flex_gated (D : Library m q) (s : Schedule q) (T : Tagged P bits m q σ r) (z : Nat) :
    totalFlex hh S (FinalTests.tagged (gate D pm pq) s.win T) z (s.win z) = flexGap hh S T (excluded D) z (s.win z) := by
  unfold totalFlex Phase.Randomize.avg flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.flexTotal,FinalTests.flex_player,EndFilter.flex_rate,scored]

theorem RawYes.rate (yes : RawYes hh S s u A) (z : Nat) :
    totalRaw m q h hh S A z (s.win z) = rawGap hh S A q (vote m) z (s.win z) := by
  rw [raw_accept hh S A q]
  unfold rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ congrArg diff (funext fun bit ↦ ?_))
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  ext ω
  exact ⟨fun hit ↦ hit.2,fun guess ↦ by
    obtain ⟨_,hit,_⟩ := yes z j bit ω guess
    exact hit.1⟩

theorem raw_gated (D : Library m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original (gate D pm pq) s.win A) z (s.win z) = rawGap hh S A q (excluded D) z (s.win z) := by
  unfold totalRaw Phase.Randomize.avg rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.rawTotal,FinalTests.raw_player,EndFilter.raw_rate,scored]

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
