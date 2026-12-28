module

public import Proofs.BeeKEM.Security.CommonCostPolicy
public import Proofs.BeeKEM.Security.CommonOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory IdealSecret Batch.Path
open Lottery (Short RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged originals_limit tagged_limit)
open Residual (magnitude rawPart flexPart)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h L M B p : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {J : Series m q L M} (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (V : Engine J)

section Raw

structure OriginalGames (X : RawPolicy P bits m σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ Original.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ Original.Cipher V X h a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (L z * budget q z)) (Original.Output V X h)

variable {S len V} {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : Short L) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ Public.Reads use (originals q A z))
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : OriginalGames (h := h) S len V X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (rawPart q (rules J) hh K e S (originals q A)))) ∧
    Reliable m q h hh K e S (originals q A) := by
  obtain ⟨l,r,o⟩ := Original.permits V hh e fill A pad X pm pq ph pl pp cost base actor
  exact raw_one v pm pq ph pb positive size fixed small (originals_limit q A) room valid
    games.independent games.lengths games.nike games.se games.output l r o

end Raw

section Flex

structure DerivedGames (X : FlexPolicy P bits m q σ)
    (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ TaggedCost.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ TaggedCost.Cipher V X h a ∧ Oracle.Single.Allowed len a)

variable {S len V} {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : Short L) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ ∀ t, Public.Reads use (tagged A z t))
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : DerivedGames (h := h) S len V X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (flexPart (rules J) hh K e S (tagged A) enc decode))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  obtain ⟨l,r⟩ := TaggedCost.permits V hh enc fill A pad X pm pq ph pl pp cost base actor
  exact flex_one parse v pm pq ph pb positive size fixed small (tagged_limit A) room valid
    games.uniformKey games.independent games.lengths games.nike games.se l r

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
