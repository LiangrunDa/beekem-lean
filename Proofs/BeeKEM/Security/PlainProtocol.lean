module

public import Proofs.BeeKEM.Security.PlainScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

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

open Varying (height poly_height)

abbrev CoinsAt (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Raw.Random P (Tapes P bits m q (height q)) bits (height q) (sizes m q (height q))

abbrev PublicAt (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Raw.PublicSide P (Tapes P bits m q (height q)) bits (height q) (sizes m q (height q))

structure Games (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (len : ∀ z, (P z).SK → Nat)
    (fastH : Batch.NikePrograms P (CoinsAt P bits m q) → Prop)
    (fastE : Batch.SePrograms P (CoinsAt P bits m q) → Prop)
    (fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (PublicAt P bits m q) → Prop)
    (allowed : Actors P bits m → Prop) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Raw.batch (inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len).nikeGame (fun a ↦ fastH a ∧ Batch.HKR.Admissible a)
  se : Averaging.Secure (Raw.batch (inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len).encryptionGame (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a)
  out : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (inputs m q (height q) S bits z) (bits z) (height q z)
      (sizes m q (height q) z) (budget q z * budget q z)) fastO
  left : ∀ A, allowed A → fastH (Raw.left (plans m q (height q) (Varying.positive q) e fill A pad))
  right : ∀ A, allowed A → fastE (Raw.right (plans m q (height q) (Varying.positive q) e fill A pad))
  final : ∀ A, allowed A → fastO (Raw.terminal (plans m q (height q) (Varying.positive q) e fill A pad))

def Bounded (allowed : Actors P bits m → Prop) (A : Actors P bits m) : Prop :=
  allowed A ∧ (∀ z, Game.QueryBound (A z) (q z+1)) ∧ (∀ z, Archive.Policy (A z))

variable {m q K e S} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}

theorem bounded_main
    {fastH : Batch.NikePrograms P (CoinsAt P bits m q) → Prop}
    {fastE : Batch.SePrograms P (CoinsAt P bits m q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (PublicAt P bits m q) → Prop}
    {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games m q e S fill pad len fastH fastE fastO allowed)
    (policy : Bounded m q allowed A) :
    UniformSmall (advantage m q (height q) (Varying.positive q) K e S A) ∧
      Reliable m q (height q) (Varying.positive q) K e S A :=
  main v pm pq (poly_height pq) fixed small policy.2.1 (fun _ ↦ Nat.lt_succ_self _)
    policy.2.2 games.independent games.lengths games.nike games.se games.out
    (games.left _ policy.1) (games.right _ policy.1) (games.final _ policy.1)

theorem secure {M : Nat}
    {fastH : Batch.NikePrograms P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Batch.SePrograms P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (PublicAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Players (User M) P bits → Prop}
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games (fun _ ↦ M) q e S fill pad len fastH fastE fastO allowed) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let ok := Bounded (fun _ ↦ M) q allowed
    D.experiment.Secure ok ∧ ∀ B, ok B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  secure_full (efficient := Bounded (fun _ ↦ M) q allowed)
    (fun _ ha ↦ bounded_main v (PolyBound.const M) pq fixed small games ha)

end Proofs.BeeKEM.Security.Live.Wide.Plain
