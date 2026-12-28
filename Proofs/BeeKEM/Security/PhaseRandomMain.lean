module

public import Proofs.BeeKEM.Security.PhaseRandomBound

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
variable (J : Cuts q N) {ε : Nat → ℝ≥0∞}
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

variable (pn : PolyBound N) (fixed : Dual.Fixed S ε) (small : Negligible ε)
include v pm pq ph room pn fixed small

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (program : ∀ d, ∃ (w B : Nat → Nat) (C : Nat → Audit bits q N)
        (U : Nat → ByKey.Original P bits m q h N B)
        (G : OriginalGames m q h (product w (Phase.width bits q N B)) S e),
      (∀ z, 0 < w z) ∧ PolyBound B ∧
      (∀ i, Reads J (ByKey.lift (U i)) (fun z _ ↦ A z)) ∧
      ((Accuracy d (magnitude (avg w (fun i ↦ ByKey.averageError J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)))) ∧
        G.Runs (raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A) false)) ∨
      (Accuracy d (magnitude (avg w (fun i ↦ Audit.averageLoss J
        (ByKey.lift (U i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) (C i)))) ∧
        G.Accepts (raw w (fun i ↦ Audit.rawTests J (C i) (U i) hh e fill pad A))))) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have ki := BoundAt.small (a := rawTotal m q h hh K e S A)
    (N := N) (fun z ↦ (J z).positive) pn (fun d ↦ by
      obtain ⟨w,B,C,U,G,pw,pb,reads,proof⟩ := program d
      exact raw_at J C fill pad v pm pq ph room pw pb U limit reads G proof)
  have rel := Wide.reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)
  exact ⟨ki, rel, Growth.raw_score ⟨ki, rel⟩⟩

theorem flex_main {A : Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (program : ∀ d, ∃ (w B : Nat → Nat) (C : Nat → Audit bits q N)
        (U : Nat → ByKey.Tagged P bits m q h N B)
        (G : DerivedGames m q h S enc),
      (∀ z, 0 < w z) ∧ PolyBound B ∧
      (∀ i, Reads J (U i) A) ∧
      ((Accuracy d (magnitude (avg w (fun i ↦ ByKey.averageError J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A))) ∧
        G.Runs (flex w (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A) false)) ∨
      (Accuracy d (magnitude (avg w (fun i ↦ Audit.averageLoss J
        (U i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) A (C i)))) ∧
        G.Accepts (flex w (fun i ↦ Audit.flexTests J (C i) (U i) hh e enc fill pad A))))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have ki := BoundAt.small (a := flexTotal hh K e S A enc decode)
    (N := N) (fun z ↦ (J z).positive) pn (fun d ↦ by
      obtain ⟨w,B,C,U,G,pw,pb,reads,proof⟩ := program d
      exact flex_at J C fill pad v pm pq ph room pw pb U parse limit reads G proof)
  have rel : Derived.Reliable m q h hh K e S A enc decode :=
    Derived.reliable_of_queries v pm pq ph fixed small limit
    (fun z ↦ (room z).le)
  exact ⟨ki, rel, Growth.flex_score ⟨ki, rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Randomize
