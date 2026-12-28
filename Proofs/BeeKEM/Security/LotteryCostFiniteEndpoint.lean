module

public import Proofs.BeeKEM.Security.LotteryCostRiskFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h d : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_finite (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : RawGames (h := h) S len (pinProgram m q d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    Bounded hh fill (fun z ↦ plain (e z)) pad (original q A) ∧
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      Balanced hh fill (fun z ↦ plain (e z)) pad (original q A) S d) ∧
    Reliable m q h hh K e S (originals q A) := by
  have time := poly_log pd
  have result := raw_meter (J := Pins.choices m q d) (hh := hh) v pm pq ph (Cover.log_iff.mp pd)
    (fun z ↦ positive _ _) (fun z ↦ factor _ _ _) fixed small room
    (pool_short pm pq time) (pin_poly pm pq time) (pinProgram_bound m q d) games base actor
    (fun z k _ ↦ (Pins.sound _ _ _ k).covered (hh z) (K z) (e z) Data.unchanged (S z)
      (fun _ ↦ originals q A z) (fun _ ↦ originals_limit q A z) (room z))
  unfold Balanced
  rw [total_eq hh fill _ pad (original q A) S v room (fun z ↦ plain_matches (e z))]
  refine ⟨bounded hh fill _ pad _ pm pq ph ?_, result⟩
  obtain ⟨p,pp,price⟩ := actor.2
  exact ⟨p,pp,original_price price⟩

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_finite (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : FlexGames (h := h) S len (pinProgram m q d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    Bounded hh fill (fun z ↦ derived (enc z)) pad A ∧
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      Balanced hh fill (fun z ↦ derived (enc z)) pad A S d) ∧
    Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have time := poly_log pd
  have result := flex_meter (J := Pins.choices m q d) (hh := hh) parse v pm pq ph (Cover.log_iff.mp pd)
    (fun z ↦ positive _ _) (fun z ↦ factor _ _ _) fixed small room
    (pool_short pm pq time) (pin_poly pm pq time) (pinProgram_bound m q d) games base actor
    (fun z k _ ↦ (Pins.sound _ _ _ k).covered (hh z) (K z) (e z)
      (Derived.transform (enc z) (decode z)) (S z) (tagged A z) (tagged_limit A z) (room z))
  unfold Balanced
  rw [total_eq hh fill _ pad A S v room (fun z ↦ derived_matches (enc z) (parse z))]
  exact ⟨bounded hh fill _ pad A pm pq ph actor.2, result⟩

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
