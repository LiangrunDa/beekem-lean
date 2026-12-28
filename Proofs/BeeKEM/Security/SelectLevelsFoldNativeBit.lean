module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeGate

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

open Cutoff (vote)
open Many (someSlot)
open Many.Isolated (FlexYes RawYes)
variable {u : Many.Test m q} {S : Setup P bits} {hh : ∀ z, 0 < h z}
    (pq : PolyBound q)

def Includes (D : Condition m q) (u : Many.Test m q) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
    excluded D z k t → someSlot u z k t

theorem flex_yes (C : Includes D u) (s : Schedule q) (T : Tagged P bits m q σ r) :
    FlexYes hh S s u (FinalTests.tagged (gate D pq) s.win T) := by
  intro z j bit ω
  simp only [FinalTests.flex_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pq s G (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T j.val z (Derived.tags x)) bit ω
  intro yes
  apply C (s.pos z) (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ (Derived.transform (S.enc z) (S.decode z))

theorem raw_yes (C : Includes D u) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :
    RawYes hh S s u (FinalTests.original (gate D pq) s.win A) := by
  intro z j bit ω
  simp only [FinalTests.raw_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pq s G Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) bit ω
  intro yes
  apply C (s.pos z) (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ Data.unchanged

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem flex_gated (D : Condition m q) (s : Schedule q) (T : Tagged P bits m q σ r) (z : Nat) :
    totalFlex hh S (FinalTests.tagged (gate D pq) s.win T) z (s.win z) = Many.flexGap hh S T (excluded D) z (s.win z) := by
  unfold totalFlex Phase.Randomize.avg Many.flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.flexTotal,FinalTests.flex_player,EndFilter.flex_rate,scored]

theorem flex_bit (cover : Includes D u) (w : Schedule q)
    (T : Tagged P bits m q σ r) (z : Nat) :
    Many.flexGap hh S (FinalTests.tagged (gate D pq) w.win T) (vote m) z (w.win z) =
      Many.flexGap hh S T (excluded D) z (w.win z) :=
  ((flex_yes (hh := hh) (S := S) pq cover w T).rate z).symm.trans
    (flex_gated pq D w T z)

theorem raw_gated (D : Condition m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original (gate D pq) s.win A) z (s.win z) = Many.rawGap hh S A q (excluded D) z (s.win z) := by
  unfold totalRaw Phase.Randomize.avg Many.rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.rawTotal,FinalTests.raw_player,EndFilter.raw_rate,scored]

theorem raw_bit (cover : Includes D u) (w : Schedule q)
    (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    Many.rawGap hh S (FinalTests.original (gate D pq) w.win A) q (vote m) z (w.win z) =
      Many.rawGap hh S A q (excluded D) z (w.win z) :=
  ((raw_yes (hh := hh) (S := S) pq cover w A).rate z).symm.trans
    (raw_gated pq D w A z)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
