module

public import Proofs.BeeKEM.Security.NeighborhoodFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height)

variable (C : Meter.Menus m q L) (R : Nat) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)

def RawPlayer (allowed : Actors P bits m → Prop) (A : Actors P bits m) : Prop :=
  allowed A ∧ (∀ z, Game.QueryBound (A z) (q z+1)) ∧
    Logs (feasible C R) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)

def FlexPlayer (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (allowed : Derived.Actors P bits m q → Prop) (A : Derived.Actors P bits m q) : Prop :=
  allowed A ∧ (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧
    Logs (feasible C R) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A

variable {C R K e S} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem raw_main
    {fastH : Oracle.KeyPrograms P (Plain.CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits m q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits m q) → Prop}
    {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (v : Dual.Consistent K S) (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : OriginalOutput.Games (plans C R) e S fill pad len fastH fastE fastO allowed)
    (policy : RawPlayer C R K e S allowed A) :
    UniformSmall (advantage m q (height q) (Varying.positive q) K e S A) ∧
      Reliable m q (height q) (Varying.positive q) K e S A :=
  OriginalOutput.bounded_main v (width_poly pm pq pl R) pm pq fixed small games
    ⟨policy.1, policy.2.1, policy.2.2.scope (fun z _ ↦ policy.2.1 z)⟩

theorem raw_secure {M : Nat} {C : Meter.Menus (fun _ ↦ M) q L}
    {fastH : Oracle.KeyPrograms P (Plain.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Players (User M) P bits → Prop}
    (v : Dual.Consistent K S) (pl : PolyBound L) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : OriginalOutput.Games (plans C R) e S fill pad len fastH fastE fastO allowed) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let ok := RawPlayer C R K e S allowed
    D.experiment.Secure ok ∧ ∀ B, ok B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  Plain.secure_full (efficient := RawPlayer C R K e S allowed)
    (fun _ ha ↦ raw_main v pl (PolyBound.const M) pq fixed small games ha)

theorem flex_main
    {fastH : Oracle.KeyPrograms P (DerivedOutput.CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (DerivedOutput.CoinsAt P bits m q) → Prop}
    {allowed : Derived.Actors P bits m q → Prop} {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : DerivedOutput.Games (plans C R) S fill pad enc len fastH fastE allowed)
    (policy : FlexPlayer C R K e S enc decode allowed A) :
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) K e S A enc decode :=
  DerivedOutput.bounded_main parse v (width_poly pm pq pl R) pm pq fixed small games
    ⟨policy.1, policy.2.1, policy.2.2.scope policy.2.1⟩

theorem flex_secure {M : Nat} {C : Meter.Menus (fun _ ↦ M) q L}
    {fastH : Oracle.KeyPrograms P (DerivedOutput.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Oracle.Single.Programs P (DerivedOutput.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Derived.Selected P bits M q → Prop}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pl : PolyBound L) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : DerivedOutput.Games (plans C R) S fill pad enc len fastH fastE allowed) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ FlexPlayer C R K e S enc decode allowed (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  Derived.secure_full (efficient := fun B ↦ FlexPlayer C R K e S enc decode allowed (Derived.actors B))
    (fun _ ha ↦ flex_main parse v pl (PolyBound.const M) pq fixed small games ha)

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood
