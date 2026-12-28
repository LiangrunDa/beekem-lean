module

public import Proofs.BeeKEM.Security.LotteryCostPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {J : Strategies m q L M} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {p : Nat → Nat} (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (V : Engine J)

section Raw

structure RawGames (X : RawPolicy P bits m σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ RawPolicy.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ RawPolicy.Cipher V X h a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (budget q z * L z * budget q z)) (RawPolicy.Output V X h)

variable {S len V} {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_meter (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pl : Short L) (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : RawGames (h := h) S len V X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ originals q A z)) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (rawPart q (rules J) hh K e S (originals q A)))) ∧ Reliable m q h hh K e S (originals q A) := by
  obtain ⟨a,b,o⟩ := RawPolicy.permits V hh e fill A pad X pm pq ph pl pp cost base actor
  exact raw_one (J := J) v pm pq ph pb positive size fixed small (originals_limit q A) room
    scope games.independent games.lengths games.nike games.se games.output a b o

end Raw

section Flex

structure FlexGames (X : FlexPolicy P bits m q σ)
    (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ FlexPolicy.Key V X h a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ FlexPolicy.Cipher V X h a ∧ Oracle.Single.Allowed len a)

variable {S len V} {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_meter (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pl : Short L) (pp : PolyBound p) (cost : Engine.Bounded V p)
    (games : FlexGames (h := h) S len V X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (tagged A z)) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (flexPart (rules J) hh K e S (tagged A) enc decode))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  obtain ⟨a,b⟩ := FlexPolicy.permits V hh enc fill A pad X pm pq ph pl pp cost base actor
  exact flex_one (J := J) parse v pm pq ph pb positive size fixed small (tagged_limit A) room
    scope games.uniformKey games.independent games.lengths games.nike games.se a b

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
