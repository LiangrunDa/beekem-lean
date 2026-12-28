module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferYes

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

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable {u : Many.Test m q}

theorem flex_gated (D : Library m q) (s : Schedule q) (T : Tagged P bits m q σ r) (z : Nat) :
    totalFlex hh S (FinalTests.tagged (gate D pm pq) s.win T) z (s.win z) = Many.flexGap hh S T (missed D) z (s.win z) := by
  unfold totalFlex Phase.Randomize.avg Many.flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.flexTotal,FinalTests.flex_player,EndFilter.flex_rate,scored]

theorem flex_bit (cover : Includes D u) (w : Schedule q)
    (T : Tagged P bits m q σ r) (z : Nat) :
    Many.flexGap hh S (FinalTests.tagged (gate D pm pq) w.win T) (vote m) z (w.win z) =
      Many.flexGap hh S T (missed D) z (w.win z) :=
  ((flex_yes (hh := hh) (S := S) pm pq cover w T).rate z).symm.trans
    (flex_gated pm pq D w T z)

theorem raw_gated (D : Library m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original (gate D pm pq) s.win A) z (s.win z) = Many.rawGap hh S A q (missed D) z (s.win z) := by
  unfold totalRaw Phase.Randomize.avg Many.rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ ?_)
  dsimp only
  rw [Residual.rawTotal,FinalTests.raw_player,EndFilter.raw_rate,scored]

theorem raw_bit (cover : Includes D u) (w : Schedule q)
    (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    Many.rawGap hh S (FinalTests.original (gate D pm pq) w.win A) q (vote m) z (w.win z) =
      Many.rawGap hh S A q (missed D) z (w.win z) :=
  ((raw_yes (hh := hh) (S := S) pm pq cover w A).rate z).symm.trans
    (raw_gated pm pq D w A z)

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
