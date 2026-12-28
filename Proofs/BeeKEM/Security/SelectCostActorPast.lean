module

public import Proofs.BeeKEM.Security.SelectCostActorMain
public import Proofs.BeeKEM.Security.CoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (requiredRules magnitude)

variable {σ : Nat → Type} {C : Menus m q L} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}

open PastLog (Complete shortfall)
open Cover (Tables Few)

def Supports (C : Menus m q L) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) : Prop :=
  Complete C hh K e S f A ∨ ∃ d, ∃ T : Tables m q d L, C = T.menus ∧ Few hh K e S f A d

theorem Supports.transfer
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} (ok : Supports C hh K e S f A) :
    UniformSmall (magnitude (fun z k ↦
      Residual.gap (requiredRules C z k) (hh z) (K z) (e z) (f z) (S z) (A z) k)) ↔
    UniformSmall (magnitude (shortfall hh K e S f A)) := by
  rcases ok with full | ⟨d, T, rfl, few⟩
  · exact full.small_iff
  · exact T.small_iff few

theorem supports_flex (T : Tables m q (Cover.need q) L)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : DerivedCode P bits m q σ) :
    Supports T.menus hh K e S f (tagged B) :=
  .inr ⟨_, T, rfl, Cover.few hh K e S f _ (tagged_limit B)⟩

theorem supports_raw (T : Tables m q (Cover.need q) L)
    (A : Original P bits m σ) :
    Supports T.menus hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) :=
  .inr ⟨_, T, rfl, Cover.few hh K e S _ _ (fun z _ ↦ originals_limit q A z)⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

section Raw

variable {X : RawPolicy P bits m q h L σ} {A : Original P bits m σ}

theorem raw_window
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : RawGames S len X e)
    (base : X.base e fill pad) (menus : X.menu C) (actor : X.Allowed A)
    (full : Supports C hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (shortfall (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
      Reliable m q h hh K e S (originals q A) := by
  have res := raw_residual (hh := hh) v pm pq ph pl fixedCalls small room games base menus actor
  exact ⟨res.1.trans full.transfer, res.2⟩

end Raw

section Flex

variable {X : FlexPolicy P bits m q h L σ} {B : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_window
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : FlexGames S len X enc)
    (base : X.base enc fill pad) (menus : X.menu C) (actor : X.Allowed B)
    (full : Supports C hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged B)) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ↔
      UniformSmall (magnitude (shortfall (q := q) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged B)))) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  have res := flex_residual (hh := hh) parse v pm pq ph pl fixedCalls small room games base menus actor
  exact ⟨res.1.trans full.transfer, res.2⟩

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
