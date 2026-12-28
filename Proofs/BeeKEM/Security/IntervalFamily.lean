module

public import Proofs.BeeKEM.Security.IntervalRecovery
public import Proofs.BeeKEM.Security.NeighborhoodFamily
public import Proofs.BeeKEM.Security.SelectCostRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height)

variable (m q : Nat → Nat) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)

abbrev widths := fun z ↦ width (m z) (q z)

def menus : Meter.Menus m q (widths m q) := fun z _ ↦ menu (m z) (q z)

abbrev plans : Strategies m q (widths m q) := Meter.requiredPlans (menus m q)

def tests : Neighborhood.Tests m q := fun _ _ ↦ Good

def RawPlayer (allowed : Actors P bits m → Prop) (A : Actors P bits m) : Prop :=
  allowed A ∧ (∀ z, Game.QueryBound (A z) (q z+1)) ∧
    Neighborhood.Logs (tests m q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)

def FlexPlayer (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (allowed : Derived.Actors P bits m q → Prop) (A : Derived.Actors P bits m q) : Prop :=
  allowed A ∧ (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧
    Neighborhood.Logs (tests m q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A

variable {m q K e S}

theorem scope {f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z)}
    {A : Derived.Actors P bits m q} (ok : Neighborhood.Logs (tests m q) K e S f A)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1)) :
    ∀ z k, 1 ≤ k → Select.Scope (plans m q z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k := by
  intro z k hk
  apply Neighborhood.Checked.scope (C := menu (m z) (q z)) _ (limit z) (Nat.lt_succ_self _)
  exact (ok z k hk).mono fun _ _ h ↦ Good.covers h k

theorem RawPlayer.bounded {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (p : RawPlayer m q K e S allowed A) :
    OriginalOutput.Bounded (plans m q) K e S allowed A :=
  ⟨p.1, p.2.1, scope p.2.2 (fun z _ ↦ p.2.1 z)⟩

theorem FlexPlayer.bounded {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK} {allowed : Derived.Actors P bits m q → Prop}
    {A : Derived.Actors P bits m q} (p : FlexPlayer m q K e S enc decode allowed A) :
    DerivedOutput.Bounded (plans m q) K e S enc decode allowed A :=
  ⟨p.1, p.2.1, scope p.2.2 p.2.1⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval
