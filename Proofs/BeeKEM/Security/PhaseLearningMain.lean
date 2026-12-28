module

public import Proofs.BeeKEM.Security.PhaseLearningTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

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
variable {m q h N w p t : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (Amount magnitude)
open ByKey (Audit)
open Randomize (product)

variable {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (C : Audit bits q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pw : ∀ z, 0 < w z)

def slots (bits q N w p : Nat → Nat) (d : Nat) :=
  product (size w (trials p d)) (Phase.width bits q N (trials p d))

def rawTests (R : Basic P bits m q h N w)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (A : Actors P bits m) (p : Nat → Nat) (d : Nat) :
    Randomize.Original P bits m q h (slots bits q N w p d) :=
  Randomize.raw (size w (trials p d)) fun i ↦
    Audit.rawTests J C (original R pw (trials_pos p d) i) hh e fill pad A

def flexTests (R : Tagged P bits m q h N w)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z))
    (A : Derived.Actors P bits m q) (p : Nat → Nat) (d : Nat) :
    Randomize.Derived P bits m q h (slots bits q N w p d) :=
  Randomize.flex (size w (trials p d)) fun i ↦
    Audit.flexTests J C (tagged R pw (trials_pos p d) i) hh e enc fill pad A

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

include v pm pq ph pn pp fixed small room rare

theorem raw_main (R : Basic P bits m q h N w) {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Fits J (lift R) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C p err)
    (tests : ∀ d, ∃ G : OriginalGames m q h (slots bits q N w p d) S e,
      (C = (fun _ _ _ ↦ false) ∧ G.Runs (rawTests J C fill pad pw R hh e A p d false)) ∨
        G.Accepts (rawTests J C fill pad pw R hh e A p d)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply Randomize.raw_main J fill pad v pm pq ph room pn fixed small limit
  intro d
  obtain ⟨G,fit⟩ := tests d
  refine ⟨size w (trials p d), trials p d, fun _ ↦ C, original R pw (trials_pos p d),
    G, size_pos _ pw, trials_poly pp d, fun i ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl), ?_⟩
  have le := ok.accuracy pw rare d
  rcases fit with ⟨rfl,fit⟩ | fit
  · exact Or.inl ⟨le,fit⟩
  · exact Or.inr ⟨le,fit⟩

theorem flex_main (R : Tagged P bits m q h N w) {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Fits J R hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C p err)
    (tests : ∀ d, ∃ G : DerivedGames m q h S enc,
      (C = (fun _ _ _ ↦ false) ∧ G.Runs (flexTests J C fill pad pw R hh e enc A p d false)) ∨
        G.Accepts (flexTests J C fill pad pw R hh e enc A p d)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply Randomize.flex_main J fill pad v pm pq ph room pn fixed small parse limit
  intro d
  obtain ⟨G,fit⟩ := tests d
  refine ⟨size w (trials p d), trials p d, fun _ ↦ C, tagged R pw (trials_pos p d),
    G, size_pos _ pw, trials_poly pp d, fun i ↦ ByKey.reads_all J _ _ (fun _ _ _ _ ↦ rfl), ?_⟩
  have le := ok.accuracy pw rare d
  rcases fit with ⟨rfl,fit⟩ | fit
  · exact Or.inl ⟨le,fit⟩
  · exact Or.inr ⟨le,fit⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning
