module

public import Proofs.BeeKEM.Security.PhaseLearningClosureAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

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

def rawTests (Y : Records bits m q N (widthOf bits q w))
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (A : Actors P bits m) (p : Nat → Nat) (d : Nat) :=
  Randomize.raw (HeldOut.rolls bits q w p d) (fun i ↦
    Audit.rawTests J (fun _ _ _ ↦ false) (fit P h C Y (width_pos bits q pw)
      (trials p d) i) hh e fill pad A) false

def flexTests (Y : Records bits m q N (widthOf bits q w))
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) (p : Nat → Nat) (d : Nat) :=
  Randomize.flex (HeldOut.rolls bits q w p d) (fun i ↦
    Audit.flexTests J (fun _ _ _ ↦ false) (ByKey.lift (fit P h C Y (width_pos bits q pw)
      (trials p d) i)) hh e enc fill pad A) false

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound (budget m q B W)) (pb : PolyBound B)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (rare : UniformSmall (magnitude err))

include pw src v pm pq ph pn pp pb fixed small room rare

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C err)
    (tests : ∀ d, ∃ G : OriginalGames m q h (HeldOut.slots bits q N w (budget m q B W) B d) S e,
      G.Runs (rawTests J C fill pad pw
        (records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X) hh e A (budget m q B W) d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply Randomize.raw_main J fill pad v pm pq ph room pn fixed small limit
  intro d
  obtain ⟨G,run⟩ := tests d
  let p := budget m q B W
  let R := records J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) X
  let U := fit P h C R (width_pos bits q pw) (trials p d)
  exact ⟨HeldOut.rolls bits q w p d, B, fun _ _ _ _ ↦ false, U, G,
    HeldOut.positive bits q p d pw, pb,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl),
    Or.inl ⟨ok.accuracy (fun z _ ↦ limit z) pw src pp rare d,run⟩⟩

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C err)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      G.Runs (flexTests J C fill pad pw
        (records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X) hh e enc A (budget m q B W) d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply Randomize.flex_main J fill pad v pm pq ph room pn fixed small parse limit
  intro d
  obtain ⟨G,run⟩ := tests d
  let p := budget m q B W
  let R := records J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A X
  let U := fun i ↦ ByKey.lift (fit P h C R (width_pos bits q pw) (trials p d) i)
  exact ⟨HeldOut.rolls bits q w p d, B, fun _ _ _ _ ↦ false, U, G,
    HeldOut.positive bits q p d pw, pb,
    fun _ ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl),
    Or.inl ⟨ok.accuracy limit pw src pp rare d,run⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
