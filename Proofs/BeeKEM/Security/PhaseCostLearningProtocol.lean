module

public import Proofs.BeeKEM.Security.PhaseCostLearningReplay
public import Proofs.BeeKEM.Security.PhaseCostLearningDraw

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

namespace Protocol

variable (T : Primitive P) (S : ∀ z, Sources (P z) Unit)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (D : Schedules J) (X : Learning.Meter.Checks C both)

inductive Raw (Z : RawPolicy P bits m σ) (h : Nat → Nat) :
    BasicPermit P bits m q h N (widthOf bits q (T.width m q h)) where
  | build {K : ∀ z, Keys (P z)} (hh : ∀ z, 0 < h z)
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Actor.Original P bits m σ)
      (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
      (tape : T.Fast) (law : T.Law S) :
      Raw Z h J D C _ (rawTraining D hh fill pad (T.program m q h) v src room A e) X

inductive Flex (Z : FlexPolicy P bits m q σ) (h : Nat → Nat)
    (enc : ∀ z, (P z).DK → Bits (bits z)) :
    TaggedPermit P bits m q h N (widthOf bits q (T.width m q h)) where
  | build {K : ∀ z, Keys (P z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
      (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
      (v : Dual.Consistent K S) (src : HeldOut.Exact (T.draws m q h) S)
      (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : DerivedCode P bits m q σ)
      (parse : ∀ z, Function.LeftInverse (decode z) (e z))
      (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
      (tape : T.Fast) (law : T.Law S) :
      Flex Z h enc J D C _ (flexTraining D hh fill pad (T.program m q h) v src room A enc parse) X

variable {T S e D X}
variable {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (pb : PolyBound bits)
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

variable (tape : T.Fast) (law : T.Law S) (load : Timely D) (bit : X.Fast)
include v pm pq ph pn pp fixed small room rare pb tape law load bit

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames (width_pos bits q (T.positive m q h)) p (Raw T S e D X Z h) Z both S len e)
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Packed J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C p err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  have src := law.exact m q h (G 0).independent
  exact Replay.Meter.raw_main (T.positive m q h) (tape.short pm pq ph)
    pb v pm pq ph pn pp fixed small room rare (T.program m q h) src G base actor
    (.build hh fill pad v src room A base actor tape law)
    load (tape.program pm pq ph) bit ok

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames (width_pos bits q (T.positive m q h)) p (Flex T S e D X Z h enc) Z both S len e enc)
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Packed J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C p err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  have src := law.exact m q h (G 0).independent
  exact Replay.Meter.flex_main (T.positive m q h) (tape.short pm pq ph)
    pb v pm pq ph pn pp fixed small room rare (T.program m q h) src parse G base actor
    (.build hh fill pad v src room A parse base actor tape law)
    load (tape.program pm pq ph) bit ok

end Protocol

end Proofs.BeeKEM.Security.Live.Phase.Learning.Replay.Meter
