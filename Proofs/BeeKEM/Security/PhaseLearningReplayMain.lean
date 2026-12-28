module

public import Proofs.BeeKEM.Security.PhaseLearningReplay
public import Proofs.BeeKEM.Security.PhaseLearningMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Replay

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
variable {m q h N w p t B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Method Criterion need Certified Realizes Exact)
variable {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (C : Audit bits q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pw : ∀ z, 0 < w z) {X : Drawers P m q h w} (src : Exact X S)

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

include pw src v pm pq ph pn pp fixed small room rare

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Packed J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C p err)
    (tests : ∀ d, ∃ G : OriginalGames m q h (Learning.slots bits q N (widthOf bits q w) p d) S e,
      (C = (fun _ _ _ ↦ false) ∧ G.Runs (Learning.rawTests J C fill pad (width_pos bits q pw)
          (fromTrace P h (records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X))
          hh e A p d false)) ∨
        G.Accepts (Learning.rawTests J C fill pad (width_pos bits q pw)
          (fromTrace P h (records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X))
          hh e A p d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply HeldOut.raw_main J C fill pad pw src v pm pq ph pn fixed small room rare limit
  intro d
  obtain ⟨G,fit⟩ := tests d
  let R := fromTrace P h (records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X)
  let U := original R (width_pos bits q pw) (trials_pos p d)
  exact ⟨trials p d, same m q bits N (trials p d), U, G, trials_poly pp d,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl), ok.certified _,
    realizes pw (trials_pos p d), fit⟩

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Packed J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C p err)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      (C = (fun _ _ _ ↦ false) ∧ G.Runs (Learning.flexTests J C fill pad (width_pos bits q pw)
          (lift (fromTrace P h (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X)))
          hh e enc A p d false)) ∨
        G.Accepts (Learning.flexTests J C fill pad (width_pos bits q pw)
          (lift (fromTrace P h (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X)))
          hh e enc A p d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply HeldOut.flex_main J C fill pad pw src v pm pq ph pn fixed small room rare parse limit
  intro d
  obtain ⟨G,fit⟩ := tests d
  let R := fromTrace P h (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X)
  let U := fun i ↦ ByKey.lift (original R (width_pos bits q pw) (trials_pos p d) i)
  exact ⟨trials p d, same m q bits N (trials p d), U, G, trials_poly pp d,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl), ok.certified _,
    realizes pw (trials_pos p d), fit⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Replay
