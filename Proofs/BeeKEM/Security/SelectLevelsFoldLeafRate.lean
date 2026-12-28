module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafPlan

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

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

variable (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) (B : Plan m q N)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_rate (T : Tagged P bits m q σ r) (s : Schedule q) (z : Nat) :
    totalFlex hh S (FinalTests.tagged (test pm pq pn B) s.win T) z (s.win z) =
      flexScore hh S T z (s.win z) ((B z).scored (s.win z)) := by
  let e : PublicEvent m := fun z k ↦ EndFilter.scored ((test pm pq pn B).run z k) k
  have same := flex_actual hh S T e z (s.win z)
  unfold e at same
  rw [scored_eq] at same
  refine Eq.trans ?_ same.symm
  unfold totalFlex Phase.Randomize.avg flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.flexTotal,FinalTests.flex_player,EndFilter.flex_rate]

theorem raw_rate (A : Phase.Private.Original P bits m σ r) (s : Schedule q) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original (test pm pq pn B) s.win A) z (s.win z) =
      rawScore hh S A q z (s.win z) ((B z).scored (s.win z)) := by
  let e : PublicEvent m := fun z k ↦ EndFilter.scored ((test pm pq pn B).run z k) k
  have same := raw_actual hh S A q e z (s.win z)
  unfold e at same
  rw [scored_eq] at same
  refine Eq.trans ?_ same.symm
  unfold totalRaw Phase.Randomize.avg rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.rawTotal,FinalTests.raw_player,EndFilter.raw_rate]

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
