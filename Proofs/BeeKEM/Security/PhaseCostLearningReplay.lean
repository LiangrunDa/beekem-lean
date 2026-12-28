module

public import Proofs.BeeKEM.Security.PhaseLearningReplayMain
public import Proofs.BeeKEM.Security.PhaseCostLearningTrain
public import Proofs.BeeKEM.Security.PhaseCostLearningPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Replay.Meter

open Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open ByKey (Audit)
open Randomize.Meter (RawPermit FlexPermit rawGames flexGames raw_runs flex_runs raw_accepts flex_accepts)
open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Grouped.Meter (Schedules Timely)
open Phase.Auto (Cuts)

open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w p t : Nat → Nat}
    {C : Audit bits q N} {both : Bool} {X : Learning.Meter.Checks C both}
    {J : Cuts q N} {D : Schedules J}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (pw : ∀ z, 0 < w z) (sw : Short w) (pb : PolyBound bits)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (rare : UniformSmall (magnitude err))

variable {Y : Drawers P m q h w} (V : TapeCode Y) (src : HeldOut.Exact Y S)

include v pm pq ph pn pp fixed small room rare sw pb

theorem raw_main {W : BasicPermit P bits m q h N (widthOf bits q w)}
    {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames (width_pos bits q pw) p W Z both S len e) (base : Z.base e fill pad)
    (actor : RawPolicy.Allowed Z q A)
    (admit : W J D C _ (rawTraining D hh fill pad V v src room A e) X)
    (load : Timely D) (cheap : V.Fast) (bit : X.Fast)
    (ok : Packed J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C p err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  have fast := rawTraining_fast (e := e) D hh fill pad V v src room
    pb pn.clog_two pm pq ph cheap load A actor.2
  exact Replay.raw_main J C fill pad pw src v pm pq ph pn pp fixed small room rare
    (Actor.originals_limit q A) ok
    (raw_tests pb pm pq ph pn.clog_two pp _ (width_short pb pq sw)
      G base actor admit load fast bit)

theorem flex_main {W : TaggedPermit P bits m q h N (widthOf bits q w)}
    {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames (width_pos bits q pw) p W Z both S len e enc) (base : Z.base enc fill pad)
    (actor : FlexPolicy.Allowed Z A)
    (admit : W J D C _ (flexTraining D hh fill pad V v src room A enc parse) X)
    (load : Timely D) (cheap : V.Fast) (bit : X.Fast)
    (ok : Packed J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C p err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  have fast := flexTraining_fast D hh fill pad V v src room A
    pb pn.clog_two pm pq ph cheap load enc parse actor.2
  exact Replay.flex_main J C fill pad pw src v pm pq ph pn pp fixed small room rare
    parse (Actor.tagged_limit A) ok
    (flex_tests pb pm pq ph pn.clog_two pp _ (width_short pb pq sw)
      G base actor admit load fast bit)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Replay.Meter
