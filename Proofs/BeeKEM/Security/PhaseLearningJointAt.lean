module

public import Proofs.BeeKEM.Security.PhaseRandomProgram
public import Proofs.BeeKEM.Security.PhaseLearningJointAverage
public import Proofs.BeeKEM.Security.PhaseByKeyProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (magnitude rawTotal flexTotal)
open ByKey (Reads)
open Randomize (product avg)
open Phase.Auto (BoundAt Estimate)
variable {w : Nat → Nat} {d : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

variable (pw : ∀ z, 0 < w z) (pb : PolyBound B)
include v pm pq ph room pw pb

theorem raw_at (U : Nat → ByKey.Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : ∀ i, Reads J (ByKey.lift (U i)) (fun z _ ↦ A z))
    (G : OriginalGames m q h (product w (Phase.width bits q N B)) S e)
    (ok : (Accuracy d (magnitude (avg w (fun i ↦ averageRisk J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)))) ∧
        G.Runs (Randomize.raw w (fun i ↦ ByKey.rawTests J (U i) hh e fill pad A) false))) :
    BoundAt (rawTotal m q h hh K e S A) N d := by
  let D := (fun i ↦ ByKey.rawTests J (U i) hh e fill pad A)
  have bound := Randomize.raw_estimate (S := S) (r := fun i ↦ averageRisk J (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (u := fun i ↦ ByKey.averageMiss J (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (a := rawTotal m q h hh K e S A) D pw (fun z ↦ (J z).positive)
    (fun i ↦ raw_estimate (hh := hh) (e := e) J fill pad v room G.independent (U i) limit (reads i))
  have alg : Randomize.Aligned D e := fun i ↦ ByKey.raw_shape J (U i) hh e fill pad A
  obtain ⟨small,fit⟩ := ok
  exact bound.direct pq ph pb small (Randomize.raw_small v pm pq ph G alg false fit)

theorem flex_at (U : Nat → ByKey.Tagged P bits m q h N B) {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : ∀ i, Reads J (U i) A)
    (G : DerivedGames m q h S enc)
    (ok : (Accuracy d (magnitude (avg w (fun i ↦ averageRisk J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A))) ∧
        G.Runs (Randomize.flex w (fun i ↦ ByKey.flexTests J (U i) hh e enc fill pad A) false))) :
    BoundAt (flexTotal hh K e S A enc decode) N d := by
  let D := (fun i ↦ ByKey.flexTests J (U i) hh e enc fill pad A)
  have bound := Randomize.flex_estimate (S := S) (r := fun i ↦ averageRisk J (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A)
    (u := fun i ↦ ByKey.averageMiss J (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A)
    (a := flexTotal hh K e S A enc decode) D pw (fun z ↦ (J z).positive)
    (fun i ↦ flex_estimate (hh := hh) J fill pad v room G.independent (U i) parse G.uniformKey limit (reads i))
  obtain ⟨small,fit⟩ := ok
  exact bound.direct pq ph pb small (Randomize.flex_small v pm pq ph G false fit)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
