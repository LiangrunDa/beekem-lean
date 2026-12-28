module

public import Proofs.BeeKEM.Security.VaryMain
public import Proofs.BeeKEM.Security.LiveTaggedSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

abbrev height (q : Nat → Nat) := fun z ↦ Nat.clog 2 (q z + 2) + 1
abbrev positive (q : Nat → Nat) : ∀ z, 0 < height q z := fun _ ↦ Nat.succ_pos _

theorem poly_height {q : Nat → Nat} (pq : PolyBound q) : PolyBound (height q) :=
  (pq.add (PolyBound.const 2)).clog_two.add (PolyBound.const 1)

abbrev CoinsAt (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Flex.Random P (Tapes P bits m q (height q)) bits (height q) (sizes m q (height q))

structure Games (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (len : ∀ z, (P z).SK → Nat)
    (fastH : Batch.NikePrograms P (CoinsAt P bits m q) → Prop)
    (fastE : Batch.SePrograms P (CoinsAt P bits m q) → Prop)
    (allowed : Derived.Actors P bits m q → Prop) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Flex.batch (inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len).nikeGame (fun a ↦ fastH a ∧ Batch.HKR.Admissible a)
  se : Averaging.Secure (Flex.batch (inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len).encryptionGame
    (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a)
  left : ∀ A, allowed A → fastH (Flex.left (plans m q (height q) (positive q) fill A enc pad))
  right : ∀ A, allowed A → fastE (Flex.right (plans m q (height q) (positive q) fill A enc pad))

def Bounded (allowed : Derived.Actors P bits m q → Prop)
    (A : Derived.Actors P bits m q) : Prop :=
  allowed A ∧ (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧ (∀ z t, NeverCompromise (A z t))

variable {m q K e S} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}

theorem bounded_main
    {fastH : Batch.NikePrograms P (CoinsAt P bits m q) → Prop}
    {fastE : Batch.SePrograms P (CoinsAt P bits m q) → Prop}
    {allowed : Derived.Actors P bits m q → Prop} {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games m q S fill pad enc len fastH fastE allowed)
    (policy : Bounded m q allowed A) :
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode :=
  main parse v pm pq (poly_height pq) fixed small policy.2.1 (fun _ ↦ Nat.lt_succ_self _)
    policy.2.2 games.independent games.uniformKey games.lengths games.nike games.se
    (games.left _ policy.1) (games.right _ policy.1)

theorem secure {M : Nat}
    {fastH : Batch.NikePrograms P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Batch.SePrograms P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Derived.Selected P bits M q → Prop}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games (fun _ ↦ M) q S fill pad enc len fastH fastE allowed) :
    let F := Derived.family M q (height q) (positive q) K e S enc decode
    let ok := fun B ↦ Bounded (fun _ ↦ M) q allowed (Derived.actors B)
    F.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (positive q) K e enc decode B).Correct F.law :=
  Derived.secure_selected (efficient := Bounded (fun _ ↦ M) q allowed)
    (fun _ ha ↦ bounded_main parse v (PolyBound.const M) pq fixed small games ha)

end Proofs.BeeKEM.Security.Live.Wide.Varying
