module

public import Proofs.BeeKEM.Security.PhaseLearningPruneRemainder
public import Proofs.BeeKEM.Security.PhaseCostPruneTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter

open BatchFit.Meter (Codes Fast)
open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude rawTotal flexTotal)
open Phase.Auto (BoundAt)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W w p t : Nat → Nat}
    {C : BatchFit.Plans bits m q N B W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pB : PolyBound B) (pW : PolyBound W) (code : Fast U)
include v pb pm pq ph pn room tape law load pB pW code

theorem raw_close {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (d : Nat) (G : Randomize.Meter.RawGames h (Raw D U T S e h Z d) Z false S len e) :
    Residual.Close (Joint.perStage N (rawTotal m q h hh K e S (originals q A)))
      (Prune.remainder J hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
        C (T.draws m q h) (T.positive m q h) (trials m q B W d)) := by
  obtain ⟨L,hL⟩ := raw_at (hh := hh) v pb pm pq ph pn.clog_two pB pW room tape law load
    code d G base actor
  let pw := T.positive m q h
  let R := Joint.records J hh K e (fun _ ↦ Data.unchanged)
    (fun z _ ↦ originals q A z) (T.draws m q h)
  let V := Prune.fit P h C R (width_pos bits q pw) (trials m q B W d)
  exact Joint.raw_close J fill pad v pm pq ph room (positive bits m q B W d pw) pB
    V (Actor.originals_limit q A)
    (fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl)) L hL

theorem raw_criterion {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (d : Nat) (G : Randomize.Meter.RawGames h (Raw D U T S e h Z d) Z false S len e) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (Prune.remainder J hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
        C (T.draws m q h) (T.positive m q h) (trials m q B W d))) := by
  apply Joint.perStage_iff (a := rawTotal m q h hh K e S (originals q A))
    (fun z ↦ (J z).positive) pn
  exact raw_close (D := D) (U := U) v pb pm pq ph pn room tape law load pB pW code
    base actor d G

theorem flex_close {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (d : Nat) (G : Randomize.Meter.FlexGames h (Flex D U T S e h Z enc d) Z false S len e enc) :
    Residual.Close (Joint.perStage N (flexTotal hh K e S (Actor.tagged A) enc decode))
      (Prune.remainder J hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
        C (T.draws m q h) (T.positive m q h) (trials m q B W d)) := by
  obtain ⟨L,hL⟩ := flex_at (hh := hh) v pb pm pq ph pn.clog_two pB pW room tape law load
    code parse d G base actor
  let pw := T.positive m q h
  let R := Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
    (Actor.tagged A) (T.draws m q h)
  let V := Prune.fit P h C R (width_pos bits q pw) (trials m q B W d)
  exact Joint.flex_close J fill pad v pm pq ph room (positive bits m q B W d pw) pB
    (fun i ↦ ByKey.lift (V i)) parse (Actor.tagged_limit A)
    (fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl)) L hL

theorem flex_criterion {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (d : Nat) (G : Randomize.Meter.FlexGames h (Flex D U T S e h Z enc d) Z false S len e enc) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ↔
      UniformSmall (magnitude (Prune.remainder J hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
        C (T.draws m q h) (T.positive m q h) (trials m q B W d))) := by
  apply Joint.perStage_iff (a := flexTotal hh K e S (Actor.tagged A) enc decode)
    (fun z ↦ (J z).positive) pn
  exact flex_close (D := D) (U := U) v pb pm pq ph pn room tape law load pB pW code
    parse base actor d G

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter
