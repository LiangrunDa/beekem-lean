module

public import Proofs.BeeKEM.Security.IntervalOffset

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval.Offsets

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height)

abbrev Grid (m L : Nat → Nat) := ∀ z, Nat → Offsets (m z) (L z)

variable (T : Grid m L) (q : Nat → Nat) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)

def menus : Meter.Menus m q L := fun z k ↦ (T z k).menu (q z)

abbrev plans : Strategies m q L := Meter.requiredPlans (menus T q)

def tests : Neighborhood.Tests m q := fun z k ↦ (T z k).Allows

def RawPlayer (allowed : Actors P bits m → Prop) (A : Actors P bits m) : Prop :=
  allowed A ∧ (∀ z, Game.QueryBound (A z) (q z+1)) ∧
    Neighborhood.Logs (tests T q) K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)

def FlexPlayer (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (allowed : Derived.Actors P bits m q → Prop) (A : Derived.Actors P bits m q) : Prop :=
  allowed A ∧ (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧
    Neighborhood.Logs (tests T q) K e S (fun z ↦ Derived.transform (enc z) (decode z)) A

variable {T q K e S}

theorem scope {f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z)}
    {A : Derived.Actors P bits m q} (ok : Neighborhood.Logs (tests T q) K e S f A)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1)) :
    ∀ z k, 1 ≤ k → Select.Scope (plans T q z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k := by
  intro z k hk
  apply Neighborhood.Checked.scope (C := (T z k).menu (q z)) _ (limit z) (Nat.lt_succ_self _)
  exact (ok z k hk).mono fun _ _ h ↦ Allows.cover h k

theorem RawPlayer.bounded {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (p : RawPlayer T q K e S allowed A) :
    OriginalOutput.Bounded (plans T q) K e S allowed A :=
  ⟨p.1, p.2.1, scope p.2.2 (fun z _ ↦ p.2.1 z)⟩

theorem FlexPlayer.bounded {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK} {allowed : Derived.Actors P bits m q → Prop}
    {A : Derived.Actors P bits m q} (p : FlexPlayer T q K e S enc decode allowed A) :
    DerivedOutput.Bounded (plans T q) K e S enc decode allowed A :=
  ⟨p.1, p.2.1, scope p.2.2 p.2.1⟩

theorem RawPlayer.interval {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (p : RawPlayer T q K e S allowed A) : Interval.RawPlayer m q K e S allowed A :=
  ⟨p.1, p.2.1, p.2.2.weaken fun _ _ _ _ hit ↦ Allows.good hit⟩

theorem FlexPlayer.interval {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK} {allowed : Derived.Actors P bits m q → Prop}
    {A : Derived.Actors P bits m q} (p : FlexPlayer T q K e S enc decode allowed A) :
    Interval.FlexPlayer m q K e S enc decode allowed A :=
  ⟨p.1, p.2.1, p.2.2.weaken fun _ _ _ _ hit ↦ Allows.good hit⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval.Offsets
