module

public import Proofs.BeeKEM.Security.LotteryCostHonest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open IdealSecret MeasureTheory Batch.Path
open Meter.Actor (DerivedCode tagged originals)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h d : Nat → Nat} {σ : Nat → Type}

abbrev Maps (P : Nat → Suite) (bits : Nat → Nat) :=
  ∀ z, MapKey (P z) (bits z)

def controls (m q : Nat → Nat) (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK)
    (g : Maps P bits) (pad : ∀ z, Bits (bits z)) : Backends P bits m q h :=
  fun z ↦ setup (hh z) (fill z) (g z) (pad z)

variable (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (g : Maps P bits)
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ)

theorem limited (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (actor : ∃ p, PolyBound p ∧ Meter.Actor.FlexPrice p A) :
    Limited A (controls m q hh fill g pad) := by
  obtain ⟨p,pp,price⟩ := actor
  exact ⟨_, cost_poly pm pq ph pp, fun z k ↦ steps (hh z) (fill z) (g z) (pad z)
    (A z) k (price z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem measured_eq (v : Dual.Consistent K S) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (go : ∀ z, Matches (g z) (e z) (f z)) :
    measured S A (controls m q hh fill g pad) = remaining hh K e S f (tagged A) := by
  funext z k
  exact exact_gap (hh z) (fill z) (g z) (pad z) (A z) k (S z) (v z) (room z) (go z)

variable {hh fill pad} {ε : Nat → ℝ≥0∞} {len : ∀ z, (P z).SK → Nat}

section Raw

variable {X : RawPolicy P bits m σ} {B : Meter.Actor.Original P bits m σ}

theorem raw (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Pins.Few (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q B z) d)
    (games : RawGames (h := h) S len (pinProgram m q d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q B) :
    let V := controls m q hh fill (fun z ↦ plain (e z)) pad
    Limited (original q B) V ∧
    (UniformSmall (advantage m q h hh K e S (originals q B)) ↔
      UniformSmall (Residual.magnitude (measured S (original q B) V))) ∧
    Reliable m q h hh K e S (originals q B) := by
  dsimp only
  rw [measured_eq hh fill _ pad (original q B) v room (fun z ↦ plain_matches (e z))]
  refine ⟨limited hh fill _ pad _ pm pq ph ?_, pin_raw v pm pq ph pd fixed small room ok games base actor⟩
  obtain ⟨p,pp,price⟩ := actor.2
  exact ⟨p,pp,original_price price⟩

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Pins.Few hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) d)
    (games : FlexGames (h := h) S len (pinProgram m q d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    let V := controls m q hh fill (fun z ↦ derived (enc z)) pad
    Limited A V ∧
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (Residual.magnitude (measured S A V))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  dsimp only
  rw [measured_eq hh fill _ pad A v room (fun z ↦ derived_matches (enc z) (parse z))]
  exact ⟨limited hh fill _ pad _ pm pq ph actor.2,
    pin_flex parse v pm pq ph pd fixed small room ok games base actor⟩

end Flex
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
