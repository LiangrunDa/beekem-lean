module

public import Proofs.BeeKEM.Security.CommonAdaptiveFinite
public import Proofs.BeeKEM.Security.CommonRouteSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

abbrev Tuples (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) :=
  ∀ z : Nat, Nat → Decision (P z) (m z) (q z) (h z) (X z)

abbrev Policies (P : Nat → Suite) (X : Nat → Type) (m q h : Nat → Nat) :=
  ∀ z : Nat, Nat → Policy (P z) (m z) (q z) (h z) (X z)

variable (J : Route.Meter.Designs X m q L M) (U : Tuples P X m q h) (T : Policies P X m q h)

def spread : Route.Meter.Designs (fun z ↦ Option (X z)) m q L M :=
  fun z k ↦ extend (J z k)

def policies : Policies P X m q h := fun z k _ ↦ U z k

def paths : Routes P (fun z ↦ Option (X z)) m q h :=
  fun z k ↦ route (J z k) (T z k)

def rawPick : Route.Meter.Originals P (fun z ↦ Option (X z)) m q h L :=
  fun z k ↦ original (J z k) (U z k)

def flexPick : Route.Meter.Tagged P (fun z ↦ Option (X z)) m q h L :=
  fun z k ↦ exported (J z k) (T z k)

theorem raw_choice (K : ∀ z, Keys (P z)) : ∀ z k, 1 ≤ k → ∀ r,
    RawMatch (paths J (policies U) z k) (branch (spread J z k) r) (K z) (rawPick J U z k r) :=
  fun z k _ ↦ raw_match (J z k) (K z) (U z k)

theorem flex_choice (K : ∀ z, Keys (P z)) : ∀ z k, 1 ≤ k → ∀ r,
    FlexMatch (paths J T z k) (branch (spread J z k) r) (K z) (flexPick J T z k r) :=
  fun z k _ ↦ flex_match (J z k) (T z k) (K z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}
variable {J T} {A : Derived.Actors P bits m q}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

def Supported (J : Route.Meter.Designs X m q L M) (T : Policies P X m q h)
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → Supports (J z k) (T z k) (S z) (A z)

theorem valid (ok : Supported J T S A) : Valid (paths J T) (spread J) S A :=
  fun z k hk ↦ ⟨stable _ _, reads _ _ _ _ (ok z k hk)⟩

theorem complete (yes : ∀ z k, 1 ≤ k → Covers (J z k) (T z k) (S z) (A z)
      (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)) :
    Complete (paths J T) (spread J) hh K e S f A :=
  fun z k hk ↦ (covers_iff ..).mp (yes z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
