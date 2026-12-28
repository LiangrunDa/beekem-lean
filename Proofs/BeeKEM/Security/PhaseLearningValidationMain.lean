module

public import Proofs.BeeKEM.Security.PhaseLearningAccuracy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut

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

variable {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
variable (J : Cuts q N) (C : Audit bits q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (pw : ∀ z, 0 < w z) {X : Drawers P m q h w} (src : Exact X S)

def rolls (bits q w p : Nat → Nat) (d : Nat) := size (widthOf bits q w) (trials p d)

def slots (bits q N w p B : Nat → Nat) (d : Nat) :=
  Randomize.product (rolls bits q w p d) (Phase.width bits q N B)

theorem positive (bits q p : Nat → Nat) (d : Nat) (pw : ∀ z, 0 < w z) :
    ∀ z, 0 < rolls bits q w p d z :=
  size_pos _ (width_pos bits q pw)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (rare : UniformSmall (magnitude err))

include pw src v pm pq ph pn fixed small room rare

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (program : ∀ d, ∃ (B : Nat → Nat) (F : Method bits m q N (trials p d))
        (U : Nat → ByKey.Original P bits m q h N B)
        (G : OriginalGames m q h (slots bits q N w p B d) S e),
      PolyBound B ∧
      (∀ i, ByKey.Reads J (ByKey.lift (U i)) (fun z _ ↦ A z)) ∧
      Certified J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C F p err ∧
      Realizes J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) F X (fun i ↦ ByKey.lift (U i)) ∧
      ((C = (fun _ _ _ ↦ false) ∧
        G.Runs (Randomize.raw (rolls bits q w p d)
            (fun i ↦ Audit.rawTests J C (U i) hh e fill pad A) false)) ∨
        G.Accepts (Randomize.raw (rolls bits q w p d)
            (fun i ↦ Audit.rawTests J C (U i) hh e fill pad A)))) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  apply Randomize.raw_main J fill pad v pm pq ph room pn fixed small limit
  intro d
  obtain ⟨B,F,U,G,pb,read,cert,real,fit⟩ := program d
  refine ⟨rolls bits q w p d, B, fun _ ↦ C, U, G, positive bits q p d pw, pb, read, ?_⟩
  have le := cert.accuracy (fun z _ ↦ limit z) pw src rare real
  rcases fit with ⟨rfl,fit⟩ | fit
  · exact Or.inl ⟨le,fit⟩
  · exact Or.inr ⟨le,fit⟩

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (program : ∀ d, ∃ (B : Nat → Nat) (F : Method bits m q N (trials p d))
        (U : Nat → ByKey.Tagged P bits m q h N B)
        (G : DerivedGames m q h S enc),
      PolyBound B ∧
      (∀ i, ByKey.Reads J (U i) A) ∧
      Certified J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C F p err ∧
      Realizes J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) A F X U ∧
      ((C = (fun _ _ _ ↦ false) ∧
        G.Runs (Randomize.flex (rolls bits q w p d)
            (fun i ↦ Audit.flexTests J C (U i) hh e enc fill pad A) false)) ∨
        G.Accepts (Randomize.flex (rolls bits q w p d)
            (fun i ↦ Audit.flexTests J C (U i) hh e enc fill pad A)))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  apply Randomize.flex_main J fill pad v pm pq ph room pn fixed small parse limit
  intro d
  obtain ⟨B,F,U,G,pb,read,cert,real,fit⟩ := program d
  refine ⟨rolls bits q w p d, B, fun _ ↦ C, U, G, positive bits q p d pw, pb, read, ?_⟩
  have le := cert.accuracy limit pw src rare real
  rcases fit with ⟨rfl,fit⟩ | fit
  · exact Or.inl ⟨le,fit⟩
  · exact Or.inr ⟨le,fit⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut
