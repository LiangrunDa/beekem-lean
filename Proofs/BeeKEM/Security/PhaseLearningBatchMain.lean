module

public import Proofs.BeeKEM.Security.PhaseLearningBatchAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

variable {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (C : Plans bits m q N B W)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pw : ∀ z, 0 < w z) {X : Drawers P m q h w} (src : Exact X S)

def rawTests (Y : Joint.Records bits m q N (widthOf bits q w))
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (A : Actors P bits m) (d : Nat) :=
  Randomize.raw (rolls bits m q w B W d) (fun i ↦
    ByKey.rawTests J (fit P h C Y (width_pos bits q pw)
      (trials m q B W d) i) hh e fill pad A) false

def flexTests (Y : Joint.Records bits m q N (widthOf bits q w))
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) (d : Nat) :=
  Randomize.flex (rolls bits m q w B W d) (fun i ↦
    ByKey.flexTests J (ByKey.lift (fit P h C Y (width_pos bits q pw)
      (trials m q B W d) i)) hh e enc fill pad A) false

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (pb : PolyBound B)
    (pwf : PolyBound W) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include pw src v pm pq ph pn pb fixed small room

theorem raw_of_empirical {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Learns J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C X)
    (tests : ∀ d, ∃ G : OriginalGames m q h (slots bits m q N w B W d) S e,
      G.Runs (rawTests J C fill pad pw
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X) hh e A d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply Joint.raw_from_risk J fill pad v pm pq ph room pn fixed small limit
  intro d
  obtain ⟨G,run⟩ := tests d
  let R := Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X
  let U := fit P h C R (width_pos bits q pw) (trials m q B W d)
  exact ⟨rolls bits m q w B W d, B, U, G,
    positive bits m q B W d pw, pb,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl),
    ⟨ok.accuracy (fun z _ ↦ limit z) pw src d,run⟩⟩

theorem flex_of_empirical {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Learns J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A C X)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      G.Runs (flexTests J C fill pad pw
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X) hh e enc A d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply Joint.flex_from_risk J fill pad v pm pq ph room pn fixed small parse limit
  intro d
  obtain ⟨G,run⟩ := tests d
  let R := Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X
  let U := fun i ↦ ByKey.lift (fit P h C R (width_pos bits q pw) (trials m q B W d) i)
  exact ⟨rolls bits m q w B W d, B, U, G,
    positive bits m q B W d pw, pb,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl),
    ⟨ok.accuracy limit pw src d,run⟩⟩

variable (rare : UniformSmall (magnitude err))
include pwf rare

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Teachable J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C err)
    (tests : ∀ d, ∃ G : OriginalGames m q h (slots bits m q N w B W d) S e,
      G.Runs (rawTests J C fill pad pw
        (Joint.records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X) hh e A d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) :=
  raw_of_empirical J C fill pad pw src v pm pq ph pn pb fixed small room limit
    (ok.learns (fun z _ ↦ limit z) pw src pm pq pb pwf rare) tests

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Teachable J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C err)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      G.Runs (flexTests J C fill pad pw
        (Joint.records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X) hh e enc A d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) :=
  flex_of_empirical J C fill pad pw src v pm pq ph pn pb fixed small room parse limit
    (ok.learns limit pw src pm pq pb pwf rare) tests

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
