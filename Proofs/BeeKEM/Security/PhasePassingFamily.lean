module

public import Proofs.BeeKEM.Security.PhasePassingReady
public import Proofs.BeeKEM.Security.SelectCostActorProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Passing

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Varying (height positive poly_height)
open Select.Meter (Actor)
open Select.Meter.Actor (RawPolicy FlexPolicy RawGames FlexGames)

variable {P : Nat → Suite} {bits m q : Nat → Nat} {σ : Nat → Type}

abbrev width (m q : Nat → Nat) := fun z ↦ Interval.width (m z) (q z)

def menus (m q : Nat → Nat) : Select.Meter.Menus m q (width m q) :=
  fun z _ ↦ menu (m z) (q z)

abbrev plans (m q : Nat → Nat) := Select.Meter.requiredPlans (menus m q)

def RawClass (X : RawPolicy P bits m q (height q) (width m q) σ) (A : Actors P bits m) : Prop :=
  X.Produced A ∧ ∀ z, Allowed (A z)

def FlexClass (X : FlexPolicy P bits m q (height q) (width m q) σ)
    (B : Derived.Actors P bits m q) : Prop :=
  X.Produced B ∧ ∀ z tags, Allowed (B z tags)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)} {len : ∀ z, (P z).SK → Nat}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem RawClass.bounded {X : RawPolicy P bits m q (height q) (width m q) σ}
    {A : Actors P bits m} (ok : RawClass X A) :
    OriginalOutput.Bounded (plans m q) K e S X.Produced A := by
  have limit := RawPolicy.Produced.limit ok.1
  exact ⟨ok.1,limit,fun z k _ ↦
    original (positive q z) (K z) (e z) k (S z) (limit z) (Nat.lt_succ_self _) (ok.2 z)⟩

theorem FlexClass.bounded {X : FlexPolicy P bits m q (height q) (width m q) σ}
    {A : Derived.Actors P bits m q} (ok : FlexClass X A) :
    DerivedOutput.Bounded (plans m q) K e S enc decode X.Produced A := by
  have limit := FlexPolicy.Produced.limit ok.1
  exact ⟨ok.1,limit,fun z k _ ↦
    scope (positive q z) (K z) (e z) _ k (S z) (limit z) (Nat.lt_succ_self _) (ok.2 z)⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pq fixed small

theorem raw_main {X : RawPolicy P bits m q (height q) (width m q) σ}
    (games : RawGames S len X e) (base : X.base e fill pad) (selected : X.menu (menus m q))
    {A : Actors P bits m} (ok : RawClass X A) :
    UniformSmall (advantage m q (height q) (positive q) K e S A) ∧
      Reliable m q (height q) (positive q) K e S A :=
  OriginalOutput.one_main v (Interval.width_poly pm pq) pm pq fixed small
    (games.protocol pm pq (Interval.width_poly pm pq) base selected) ok.bounded

theorem flex_main {X : FlexPolicy P bits m q (height q) (width m q) σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames S len X enc) (base : X.base enc fill pad) (selected : X.menu (menus m q))
    {A : Derived.Actors P bits m q} (ok : FlexClass X A) :
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode :=
  DerivedOutput.one_main parse v (Interval.width_poly pm pq) pm pq fixed small
    (games.protocol pm pq (Interval.width_poly pm pq) base selected) ok.bounded

omit pm in
theorem raw_secure {M : Nat}
    {X : RawPolicy P bits (fun _ ↦ M) q (height q) (width (fun _ ↦ M) q) σ}
    (games : RawGames S len X e) (base : X.base e fill pad)
    (selected : X.menu (menus (fun _ ↦ M) q)) :
    let D := Wide.protocol q (height q) (positive q) K e S M
    D.experiment.Secure (RawClass X) ∧ ∀ B, RawClass X B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  Plain.secure_full fun _ ok ↦
    raw_main v (PolyBound.const M) pq fixed small games base selected ok

omit pm in
theorem flex_secure {M : Nat}
    {X : FlexPolicy P bits (fun _ ↦ M) q (height q) (width (fun _ ↦ M) q) σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames S len X enc) (base : X.base enc fill pad)
    (selected : X.menu (menus (fun _ ↦ M) q)) :
    let D := Derived.family M q (height q) (positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  Derived.secure_full fun _ ok ↦
    flex_main v (PolyBound.const M) pq fixed small parse games base selected ok

end Passing
end Proofs.BeeKEM.Security.Live.Phase
