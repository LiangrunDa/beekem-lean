module

public import Proofs.BeeKEM.Security.LotteryCostRetryPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L t a w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {J : Strategies m q t L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {p : Nat → Nat} (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (V : Engine J)

variable {C : Meter.Menus m q w} {U : Catalogs C}

section Raw

structure OriginalGames (X : RawPolicy P bits m σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ OriginalTests.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ OriginalTests.Cipher V X h a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (budget q z * scaleSize t L z * budget q z)) (OriginalTests.Output V X h)

variable {S len V} {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_meter (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pt : Short t) (pl : PolyBound L) (pos : ∀ z, 0 < t z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : OriginalGames (h := h) S len V X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (part J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) := by
  obtain ⟨l,r,o⟩ := OriginalTests.permits V hh e fill A pad X pm pq ph pt pl pp cost base actor
  exact raw_one v pm pq ph pl pos fixed small (originals_limit q A) room
    games.independent games.lengths games.nike games.se games.output l r o

theorem raw (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : Frequent C hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) a)
    (games : OriginalGames (h := h) S len (menus U pos) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) := by
  have result := raw_meter (hh := hh) v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  exact ⟨result.1.trans (Retry.small_iff pos pq ok), result.2⟩

end Raw

section Flex

structure DerivedGames (X : FlexPolicy P bits m q σ)
    (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ DerivedTests.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ DerivedTests.Cipher V X h a ∧ Oracle.Single.Allowed len a)

variable {S len V} {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_meter (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pt : Short t) (pl : PolyBound L) (pos : ∀ z, 0 < t z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : DerivedGames (h := h) S len V X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (part J hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  obtain ⟨l,r⟩ := DerivedTests.permits V hh enc fill A pad X pm pq ph pt pl pp cost base actor
  exact flex_one parse v pm pq ph pl pos fixed small (tagged_limit A) room
    games.uniformKey games.independent games.lengths games.nike games.se l r

theorem flex (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : Frequent C hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) a)
    (games : DerivedGames (h := h) S len (menus U pos) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have result := flex_meter (hh := hh) parse v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  exact ⟨result.1.trans (Retry.small_iff pos pq ok), result.2⟩

end Flex
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
