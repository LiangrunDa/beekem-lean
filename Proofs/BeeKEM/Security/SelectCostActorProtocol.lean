module

public import Proofs.BeeKEM.Security.SelectCostActorPast
public import Proofs.BeeKEM.Security.OneKeyProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable {m q L : Nat → Nat} {σ : Nat → Type}

open Varying (height positive poly_height)

def RawPolicy.Produced (X : RawPolicy P bits m q (height q) L σ) (A : Actors P bits m) : Prop :=
  ∃ B, X.Allowed B ∧ originals q B = A

def FlexPolicy.Produced (X : FlexPolicy P bits m q (height q) L σ) (A : Derived.Actors P bits m q) :
    Prop := ∃ B, X.Allowed B ∧ tagged B = A

theorem RawPolicy.Produced.limit {X : RawPolicy P bits m q (height q) L σ}
    {A : Actors P bits m} (ok : X.Produced A) :
    ∀ z, Game.QueryBound (A z) (q z+1) := by
  obtain ⟨B, _, rfl⟩ := ok
  exact originals_limit q B

theorem FlexPolicy.Produced.limit {X : FlexPolicy P bits m q (height q) L σ}
    {A : Derived.Actors P bits m q} (ok : X.Produced A) :
    ∀ z t, Game.QueryBound (A z t) (q z+1) := by
  obtain ⟨B, _, rfl⟩ := ok
  exact tagged_limit B

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {K : ∀ z, BeeKEM.Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {C : Menus m q L} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

def RawPolicy.Complies (X : RawPolicy P bits m q (height q) L σ) (C : Menus m q L)
    (K : ∀ z, BeeKEM.Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Actors P bits m) : Prop :=
  X.Produced A ∧ ∀ z k, 1 ≤ k →
    Select.Original (requiredPlans C z k) (positive q z) (K z) (e z) (S z) (A z) k

def FlexPolicy.Complies (X : FlexPolicy P bits m q (height q) L σ) (C : Menus m q L)
    (K : ∀ z, BeeKEM.Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (A : Derived.Actors P bits m q) : Prop :=
  X.Produced A ∧ ∀ z k, 1 ≤ k →
    Scope (requiredPlans C z k) (positive q z) (K z) (e z) (Derived.transform (enc z) (decode z))
      (S z) (A z) k

theorem RawPolicy.Complies.bounded {X : RawPolicy P bits m q (height q) L σ}
    {A : Actors P bits m} (ok : X.Complies C K e S A) :
    OriginalOutput.Bounded (requiredPlans C) K e S X.Produced A :=
  ⟨ok.1, RawPolicy.Produced.limit ok.1, ok.2⟩

theorem FlexPolicy.Complies.bounded {X : FlexPolicy P bits m q (height q) L σ}
    {A : Derived.Actors P bits m q} (ok : X.Complies C K e S enc decode A) :
    DerivedOutput.Bounded (requiredPlans C) K e S enc decode X.Produced A :=
  ⟨ok.1, FlexPolicy.Produced.limit ok.1, ok.2⟩

theorem RawGames.protocol {X : RawPolicy P bits m q (height q) L σ} (games : RawGames S len X e)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (base : X.base e fill pad) (menus : X.menu C) :
    OriginalOutput.OneGames (requiredPlans C) e S fill pad len X.Keys X.Cipher X.Output X.Produced := by
  have permits := fun B ↦ X.permitted (.required C) (positive q) e fill B pad
    pm pq (poly_height pq) pl base menus
  refine ⟨games.independent, games.lengths, games.nike, games.se, games.output, ?_, ?_, ?_⟩
  · rintro _ ⟨B, ok, rfl⟩
    exact (permits B ok).1
  · rintro _ ⟨B, ok, rfl⟩
    exact (permits B ok).2.1
  · rintro _ ⟨B, ok, rfl⟩
    exact (permits B ok).2.2

theorem FlexGames.protocol {X : FlexPolicy P bits m q (height q) L σ}
    (games : FlexGames S len X enc)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (base : X.base enc fill pad) (menus : X.menu C) :
    DerivedOutput.OneGames (requiredPlans C) S fill pad enc len X.Keys X.Cipher X.Produced := by
  have permits := fun B ↦ X.permitted (.required C) (positive q) enc fill B pad
    pm pq (poly_height pq) pl base menus
  refine ⟨games.independent, games.uniformKey, games.lengths, games.nike, games.se, ?_, ?_⟩
  · rintro _ ⟨B, ok, rfl⟩
    exact (permits B ok).1
  · rintro _ ⟨B, ok, rfl⟩
    exact (permits B ok).2

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {M : Nat} {C : Menus (fun _ ↦ M) q L}

theorem raw_secure {X : RawPolicy P bits (fun _ ↦ M) q (height q) L σ}
    (v : Dual.Consistent K S) (pq : PolyBound q) (pl : PolyBound L)
    (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (games : RawGames S len X e) (base : X.base e fill pad) (menus : X.menu C) :
    let D := protocol q (height q) (positive q) K e S M
    let ok := X.Complies C K e S
    D.experiment.Secure ok ∧ ∀ B, ok B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full (efficient := X.Complies C K e S)
  intro B ha
  exact OriginalOutput.one_main v pl (PolyBound.const M) pq fixedCalls small
    (games.protocol (PolyBound.const M) pq pl base menus) ha.bounded

theorem flex_secure {X : FlexPolicy P bits (fun _ ↦ M) q (height q) L σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (pl : PolyBound L)
    (fixedCalls : Dual.Fixed S ε) (small : Negligible ε)
    (games : FlexGames S len X enc) (base : X.base enc fill pad) (menus : X.menu C) :
    let D := Derived.family M q (height q) (positive q) K e S enc decode
    let ok := fun B ↦ X.Complies C K e S enc decode (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full (efficient := fun B ↦ X.Complies C K e S enc decode (Derived.actors B))
  intro B ha
  exact DerivedOutput.one_main parse v pl (PolyBound.const M) pq fixedCalls small
    (games.protocol (PolyBound.const M) pq pl base menus) ha.bounded

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
