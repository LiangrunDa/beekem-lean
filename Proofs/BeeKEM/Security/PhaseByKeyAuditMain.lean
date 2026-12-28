module

public import Proofs.BeeKEM.Security.PhaseByKeyAuditProgram
public import Proofs.BeeKEM.Security.PhaseByKeyAuditAverage
public import Proofs.BeeKEM.Security.GrowthScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit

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

variable (J : Cuts q N) (C : Audit bits q N)
variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pb : PolyBound B) (pn : PolyBound N)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pb pn fixed small room

theorem raw_main {A : Actors P bits m} (U : Original P bits m q h N B)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (reads : Reads J (lift U) (fun z _ ↦ A z))
    (low : Low J (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) C)
    (G : OriginalGames m q h (width bits q N B) S e)
    (fit : G.Accepts (rawTests J C U hh e fill pad A)) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have bound := raw_estimate (hh := hh) (e := e) J C fill pad v room G.independent U limit reads
  have ki := bound.low pq ph pb (fun z ↦ (J z).positive) pn low
    (fun b ↦ raw_small J C v pm pq ph U G b ⟨fit.keys b,fit.cipher b,fit.root b⟩)
  have rel := Wide.reliable_of_queries m q h hh K e S v pm pq ph fixed small limit
    (fun z ↦ (room z).le)
  exact ⟨ki, rel, Growth.raw_score ⟨ki, rel⟩⟩

theorem flex_main {A : Derived.Actors P bits m q} (U : Tagged P bits m q h N B)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (reads : Reads J U A)
    (low : Low J U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A C)
    (G : DerivedGames m q h S enc)
    (fit : G.Accepts (flexTests J C U hh e enc fill pad A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have bound := flex_estimate (hh := hh) J C fill pad v room G.independent U parse G.uniformKey limit reads
  have ki := bound.low pq ph pb (fun z ↦ (J z).positive) pn low
    (fun b ↦ flex_small J C v pm pq ph U G b ⟨fit.keys b,fit.cipher b⟩)
  have rel : Derived.Reliable m q h hh K e S A enc decode :=
    Derived.reliable_of_queries v pm pq ph fixed small limit
    (fun z ↦ (room z).le)
  exact ⟨ki, rel, Growth.flex_score ⟨ki, rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Audit
