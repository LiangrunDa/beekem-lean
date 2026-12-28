module

public import Proofs.BeeKEM.Security.PhaseRandomProgram
public import Proofs.BeeKEM.Security.PhaseByKeyAuditMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize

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
open ByKey (Reads Audit)
open Phase.Auto (BoundAt Estimate)
variable {w : Nat → Nat} {d : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (C : Nat → Audit bits q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

variable (pw : ∀ z, 0 < w z) (pb : PolyBound B)
include v pm pq ph room pw pb

theorem raw_at (U : Nat → ByKey.Original P bits m q h N B) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : ∀ i, Reads J (ByKey.lift (U i)) (fun z _ ↦ A z))
    (G : OriginalGames m q h (product w (Phase.width bits q N B)) S e)
    (ok : (Accuracy d (magnitude (avg w (fun i ↦ ByKey.averageError J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)))) ∧
        G.Runs (raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A) false)) ∨
      (Accuracy d (magnitude (avg w (fun i ↦ Audit.averageLoss J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) (C i)))) ∧
        G.Accepts (raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A)))) :
    BoundAt (rawTotal m q h hh K e S A) N d := by
  let D := (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A)
  have bound := raw_estimate (S := S) (r := fun i ↦ ByKey.averageError J (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (u := fun i ↦ Audit.averageLoss J (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) (C i))
    (a := rawTotal m q h hh K e S A) D pw (fun z ↦ (J z).positive)
    (fun i ↦ Audit.raw_estimate (hh := hh) (e := e) J (C i) fill pad v room G.independent (U i) limit (reads i))
  have alg : Aligned D e := fun i ↦ Audit.raw_shape J (C i) (U i) hh e fill pad A
  rcases ok with ⟨risk,fit⟩ | ⟨miss,fit⟩
  · exact bound.direct pq ph pb risk (raw_small v pm pq ph G alg false fit)
  · exact bound.checked pq ph pb miss (fun b ↦
      raw_small v pm pq ph G alg b ⟨fit.keys b,fit.cipher b,fit.root b⟩)

theorem flex_at (U : Nat → ByKey.Tagged P bits m q h N B) {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : ∀ i, Reads J (U i) A)
    (G : DerivedGames m q h S enc)
    (ok : (Accuracy d (magnitude (avg w (fun i ↦ ByKey.averageError J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A))) ∧
        G.Runs (flex w (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A) false)) ∨
      (Accuracy d (magnitude (avg w (fun i ↦ Audit.averageLoss J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A (C i)))) ∧
        G.Accepts (flex w (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A)))) :
    BoundAt (flexTotal hh K e S A enc decode) N d := by
  let D := (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A)
  have bound := flex_estimate (S := S) (r := fun i ↦ ByKey.averageError J (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A)
    (u := fun i ↦ Audit.averageLoss J (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A (C i))
    (a := flexTotal hh K e S A enc decode) D pw (fun z ↦ (J z).positive)
    (fun i ↦ Audit.flex_estimate (hh := hh) J (C i) fill pad v room G.independent (U i) parse G.uniformKey limit (reads i))
  rcases ok with ⟨risk,fit⟩ | ⟨miss,fit⟩
  · exact bound.direct pq ph pb risk (flex_small v pm pq ph G false fit)
  · exact bound.checked pq ph pb miss (fun b ↦
      flex_small v pm pq ph G b ⟨fit.keys b,fit.cipher b⟩)

end Proofs.BeeKEM.Security.Live.Phase.Randomize
