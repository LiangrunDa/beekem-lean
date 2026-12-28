module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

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
variable {m q h N w L W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

variable {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (R : Rules bits m q N L W) (r : Nat)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pw : ∀ z, 0 < w z) {X : Drawers P m q h w} (src : Exact X S)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N)
    (pL : PolyBound L) (pwf : PolyBound W) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (rare : UniformSmall (magnitude err))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include pw src v pm pq ph pn pL pwf fixed small rare room

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) R r err)
    (tests : ∀ d, ∃ G : OriginalGames m q h (slots bits m q N w (groups m q L W r d) W d) S e,
      G.Runs (rawTests J (plans R r d) fill pad pw
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X) hh e A d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply raw_diagonal J fill pad pw src v pm pq ph pn fixed small room limit
  exact fun d ↦ ⟨_,W,plans R r d,err,groups_poly pm pq pL pwf r d,pwf,rare,
    ok.attains d,tests d⟩

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A R r err)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      G.Runs (flexTests J (plans R r d) fill pad pw
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X) hh e enc A d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply flex_diagonal J fill pad pw src v pm pq ph pn fixed small room parse limit
  exact fun d ↦ ⟨_,W,plans R r d,err,groups_poly pm pq pL pwf r d,pwf,rare,
    ok.attains d,tests d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
