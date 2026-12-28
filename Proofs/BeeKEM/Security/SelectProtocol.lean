module

public import Proofs.BeeKEM.Security.OracleSingleSelect
public import Proofs.BeeKEM.Security.PlainProtocol
public import Proofs.BeeKEM.Security.LaterProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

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

open Varying (height poly_height)

variable (F : Strategies m q L) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

namespace OriginalOutput

structure Games (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (len : ∀ z, (P z).SK → Nat)
    (fastH : Oracle.KeyPrograms P (Plain.CoinsAt P bits m q) → Prop)
    (fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits m q) → Prop)
    (fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits m q) → Prop)
    (allowed : Actors P bits m → Prop) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Oracle.keyGame (Raw.batch (Plain.inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len))
    (fun a ↦ fastH a ∧ Oracle.KeyAllowed a)
  se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len))
    (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a)
  out : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q (height q) S bits z) (bits z) (height q z)
      (sizes m q (height q) z) (budget q z * L z * budget q z)) fastO
  left : ∀ A, allowed A → fastH (Oracle.keyPrograms
    (RawGroups.left (rawPlans F (Varying.positive q) e fill A pad)))
  right : ∀ A, allowed A → fastE (Oracle.Single.programs
    (RawGroups.right (rawPlans F (Varying.positive q) e fill A pad)) (sizes m q (height q)))
  final : ∀ A, allowed A → fastO (RawGroups.terminal (rawPlans F (Varying.positive q) e fill A pad))

def Bounded (allowed : Actors P bits m → Prop) (A : Actors P bits m) : Prop :=
  allowed A ∧ (∀ z, Game.QueryBound (A z) (q z+1)) ∧
    ∀ z k, 1 ≤ k → Original (F z k) (Varying.positive q z) (K z) (e z) (S z) (A z) k

variable {F K e S} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}

theorem bounded_main
    {fastH : Oracle.KeyPrograms P (Plain.CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits m q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits m q) → Prop}
    {allowed : Actors P bits m → Prop} {A : Actors P bits m}
    (v : Dual.Consistent K S) (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games F e S fill pad len fastH fastE fastO allowed)
    (policy : Bounded F K e S allowed A) :
    UniformSmall (advantage m q (height q) (Varying.positive q) K e S A) ∧
      Reliable m q (height q) (Varying.positive q) K e S A :=
  raw_single v pm pq (poly_height pq) pl fixed small policy.2.1 (fun _ ↦ Nat.lt_succ_self _)
    policy.2.2 games.independent games.lengths games.nike games.se games.out
    (games.left _ policy.1) (games.right _ policy.1) (games.final _ policy.1)

theorem secure {M : Nat} {F : Strategies (fun _ ↦ M) q L}
    {fastH : Oracle.KeyPrograms P (Plain.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Players (User M) P bits → Prop}
    (v : Dual.Consistent K S) (pl : PolyBound L) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games F e S fill pad len fastH fastE fastO allowed) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let ok := Bounded F K e S allowed
    D.experiment.Secure ok ∧ ∀ B, ok B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  Plain.secure_full (efficient := Bounded F K e S allowed)
    (fun _ ha ↦ bounded_main v pl (PolyBound.const M) pq fixed small games ha)

end OriginalOutput

namespace DerivedOutput

abbrev CoinsAt (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Flex.Random P (Plain.Tapes P bits m q (height q)) bits (height q) (sizes m q (height q))

structure Games (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (len : ∀ z, (P z).SK → Nat)
    (fastH : Oracle.KeyPrograms P (CoinsAt P bits m q) → Prop)
    (fastE : Oracle.Single.Programs P (CoinsAt P bits m q) → Prop)
    (allowed : Derived.Actors P bits m q → Prop) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (Oracle.keyGame (Flex.batch (Plain.inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len))
    (fun a ↦ fastH a ∧ Oracle.KeyAllowed a)
  se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q (height q) S bits) bits
    (height q) (sizes m q (height q)) len))
    (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a)
  left : ∀ A, allowed A → fastH (Oracle.keyPrograms
    (FlexGroups.left (flexPlans F (Varying.positive q) enc fill A pad)))
  right : ∀ A, allowed A → fastE (Oracle.Single.programs
    (FlexGroups.right (flexPlans F (Varying.positive q) enc fill A pad)) (sizes m q (height q)))

def Bounded (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (allowed : Derived.Actors P bits m q → Prop)
    (A : Derived.Actors P bits m q) : Prop :=
  allowed A ∧ (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧
    ∀ z k, 1 ≤ k → Scope (F z k) (Varying.positive q z) (K z) (e z)
      (Derived.transform (enc z) (decode z)) (S z) (A z) k

variable {F K e S} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}

theorem bounded_main
    {fastH : Oracle.KeyPrograms P (CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (CoinsAt P bits m q) → Prop}
    {allowed : Derived.Actors P bits m q → Prop} {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games F S fill pad enc len fastH fastE allowed)
    (policy : Bounded F K e S enc decode allowed A) :
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) K e S A enc decode :=
  flex_single parse v pm pq (poly_height pq) pl fixed small policy.2.1 (fun _ ↦ Nat.lt_succ_self _)
    policy.2.2 games.uniformKey games.independent games.lengths games.nike games.se
    (games.left _ policy.1) (games.right _ policy.1)

theorem secure {M : Nat} {F : Strategies (fun _ ↦ M) q L}
    {fastH : Oracle.KeyPrograms P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {fastE : Oracle.Single.Programs P (CoinsAt P bits (fun _ ↦ M) q) → Prop}
    {allowed : Derived.Selected P bits M q → Prop}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pl : PolyBound L) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games F S fill pad enc len fastH fastE allowed) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun B ↦ Bounded F K e S enc decode allowed (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  Derived.secure_full (efficient := fun B ↦ Bounded F K e S enc decode allowed (Derived.actors B))
    (fun _ ha ↦ bounded_main parse v pl (PolyBound.const M) pq fixed small games ha)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select
