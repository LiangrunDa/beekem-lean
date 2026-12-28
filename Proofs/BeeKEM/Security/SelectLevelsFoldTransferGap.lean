module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferTarget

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Lottery.Retry (mean)

def included (D : Condition m q) : PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧ (D.rule z k).holds t

def excluded (D : Condition m q) : PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧ ¬ (D.rule z k).holds t

theorem apart (D : Condition m q) (z k t) (yes : included D z k t) : ¬excluded D z k t :=
  fun no ↦ no.2 yes.2

theorem split (D : Condition m q) (z k : Nat) :
    Game.Accept (U := User (m z)) k true = fun t ↦ excluded D z k t ∨ included D z k t := by
  funext t
  simp only [excluded,included]
  apply propext
  tauto

theorem accepted (D : Condition m q) (z k : Nat) :
    EndFilter.scored (D.test.run z k) k = included D z k := by
  funext t
  exact propext (and_congr_right fun _ ↦ D.eval z k t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (D : Condition m q)

theorem flex_included (T : Tagged P bits m q σ r) (w : Nat → Nat) (z : Nat) :
    totalFlex hh S (FinalTests.tagged D.test w T) z (w z) =
      Many.flexGap hh S T (included D) z (w z) := by
  unfold totalFlex Phase.Randomize.avg Many.flexGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.flexTotal
  dsimp only
  rw [FinalTests.flex_player,EndFilter.flex_rate,accepted]

theorem raw_included (A : Phase.Private.Original P bits m σ r) (w : Nat → Nat) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original D.test w A) z (w z) =
      Many.rawGap hh S A q (included D) z (w z) := by
  unfold totalRaw Phase.Randomize.avg Many.rawGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.rawTotal
  dsimp only
  rw [FinalTests.raw_player,EndFilter.raw_rate,accepted]

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
