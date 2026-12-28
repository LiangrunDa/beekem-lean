module

public import Proofs.BeeKEM.Security.SelectCostActorPolicy
public import Proofs.BeeKEM.Security.PastLogMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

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

open Residual (requiredRules magnitude rawPart flexPart)

variable {σ : Nat → Type} {C : Menus m q L} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)

section Raw

structure RawGames (X : RawPolicy P bits m q h L σ)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ X.Keys a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ X.Cipher a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (budget q z * L z * budget q z)) X.Output

variable {S len} {X : RawPolicy P bits m q h L σ} {A : Original P bits m σ}

theorem raw_main
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : RawGames S len X e)
    (base : X.base e fill pad) (menus : X.menu C) (actor : X.Allowed A)
    (scope : ∀ z k, 1 ≤ k →
      Select.Original (requiredPlans C z k) (hh z) (K z) (e z) (S z) (originals q A z) k) :
    UniformSmall (advantage m q h hh K e S (originals q A)) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨a, b, o⟩ := X.permitted (.required C) hh e fill A pad
    pm pq ph pl base menus actor
  exact Select.raw_one (F := requiredPlans C) v pm pq ph pl fixedCalls small (originals_limit q A) room scope
    games.independent games.lengths games.nike games.se games.output a b o

theorem raw_residual
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : RawGames S len X e)
    (base : X.base e fill pad) (menus : X.menu C) (actor : X.Allowed A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (rawPart q (requiredRules C) hh K e S (originals q A)))) ∧
      Reliable m q h hh K e S (originals q A) := by
  obtain ⟨a, b, o⟩ := X.permitted (.residual C) hh e fill A pad
    pm pq ph pl base menus actor
  exact Residual.raw_required (C := C) v pm pq ph pl fixedCalls small (originals_limit q A) room
    games.independent games.lengths games.nike games.se games.output a b o

end Raw

section Flex

structure FlexGames (X : FlexPolicy P bits m q h L σ)
    (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ X.Keys a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ X.Cipher a ∧ Oracle.Single.Allowed len a)

variable {S len} {X : FlexPolicy P bits m q h L σ} {B : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_main
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : FlexGames S len X enc)
    (base : X.base enc fill pad) (menus : X.menu C) (actor : X.Allowed B)
    (scope : ∀ z k, 1 ≤ k →
      Scope (requiredPlans C z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z))
        (S z) (tagged B z) k) :
    UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  obtain ⟨a, b⟩ := X.permitted (.required C) hh enc fill B pad
    pm pq ph pl base menus actor
  exact Select.flex_one (F := requiredPlans C) parse v pm pq ph pl fixedCalls small (tagged_limit B) room scope
    games.uniformKey games.independent games.lengths games.nike games.se a b

theorem flex_residual
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : FlexGames S len X enc)
    (base : X.base enc fill pad) (menus : X.menu C) (actor : X.Allowed B) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged B) enc decode) ↔
      UniformSmall (magnitude (flexPart (requiredRules C) hh K e S (tagged B) enc decode))) ∧
      Derived.Reliable m q h hh K e S (tagged B) enc decode := by
  obtain ⟨a, b⟩ := X.permitted (.residual C) hh enc fill B pad
    pm pq ph pl base menus actor
  exact Residual.flex_required (C := C) parse v pm pq ph pl fixedCalls small (tagged_limit B) room
    games.uniformKey games.independent games.lengths games.nike games.se a b

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
