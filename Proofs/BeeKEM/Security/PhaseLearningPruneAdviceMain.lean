module

public import Proofs.BeeKEM.Security.PhaseLearningPruneAdviceBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open scoped ENNReal
open Pack.Keyed (Policy)
open Pack.Keyed (publicTable publicData)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames read_all)
open Residual (rawTotal flexTotal)
open Wide.Select.Lottery (small_add)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (J : Cuts q N) (F : Fields bits m q N W) (pos : ∀ z, 0 < B z)
    {ε : Nat → ℝ≥0∞} {err : Amount} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B) (pn : PolyBound N)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pb pn fixed small room

theorem raw_main {A : Actors P bits m} (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (rare : UniformSmall (magnitude err))
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) F B err)
    (G : OriginalGames m q h B S e)
    (fit : ∀ a, G.Runs (rawTests J F pos hh e fill pad A a)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have bound := raw_estimate J F pos fill pad v room G.independent limit ok
  have ki : UniformSmall (magnitude (rawTotal m q h hh K e S A)) := by
    apply bound.reduce pq ph pb pn (fun z ↦ (J z).positive) rare
    intro a
    have test := OriginalGames.small v pm pq ph G (fit a)
      (fun z k _ j c ↦ (policy F pos z k (a z) (P z) (h z)).aligned _ _ _ _ _ _ _ j c)
      (fun _ _ _ _ _ ↦ rfl)
    exact small_add (small_add test.keys test.cipher) test.final
  have rel := Wide.reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)
  exact ⟨ki,rel,Growth.raw_score ⟨ki,rel⟩⟩

theorem flex_main {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (rare : UniformSmall (magnitude err))
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A F B err)
    (G : DerivedGames m q h S enc)
    (fit : ∀ a, G.Runs (L := B) (flexTests J F pos hh e fill pad enc A a)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have bound := flex_estimate J F pos fill pad v room G.independent parse G.uniformKey limit ok
  have ki : UniformSmall (magnitude (flexTotal hh K e S A enc decode)) := by
    apply bound.reduce pq ph pb pn (fun z ↦ (J z).positive) rare
    intro a
    have test := DerivedGames.small v pm pq ph G (fit a)
    exact small_add test.keys test.cipher
  have rel : Derived.Reliable m q h hh K e S A enc decode :=
    Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)
  exact ⟨ki,rel,Growth.flex_score ⟨ki,rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice
