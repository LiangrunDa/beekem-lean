module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleReady
public import Proofs.BeeKEM.Security.PhaseOpeningFamily
public import Proofs.BeeKEM.Security.CommonPackSyntaxActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Varying (height positive poly_height)
open Select.Meter (Actor)
open Select.Meter.Actor (RawPolicy FlexPolicy RawGames FlexGames)

variable {P : Nat → Suite} {bits m q : Nat → Nat} {σ : Nat → Type}

def RawClass (X : RawPolicy P bits m q (height q) (Interval.widths m q) σ) (A : Actors P bits m) : Prop :=
  X.Produced A ∧ ∀ z, Certified (A z)

def FlexClass (X : FlexPolicy P bits m q (height q) (Interval.widths m q) σ)
    (B : Derived.Actors P bits m q) : Prop :=
  X.Produced B ∧ ∀ z tags, Certified (B z tags)

variable (C : ∀ z, Syntax.Program (P z) (bits z) (m z) (q z))

theorem checked (ok : ∀ z, verify (C z).spec = true) (z : Nat) (tag : Wide.Slot (q z) → (P z).PK) :
    Certified (Syntax.Program.actors C z tag) :=
  .inr ⟨(C z).spec,ok z,Syntax.Program.allows C z 1 le_rfl tag⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)} {len : ∀ z, (P z).SK → Nat}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem logs {A : Derived.Actors P bits m q}
    (ok : ∀ z tags, Certified (A z tags))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z)) :
    Neighborhood.Logs (Interval.tests m q) K e S f A := by
  intro z k _
  apply ae_of_all
  intro x i y D t score
  exact (ok z (Derived.tags x)).good _ _ _ _ _ i score.1.2 score.2

theorem RawClass.player {X : RawPolicy P bits m q (height q) (Interval.widths m q) σ}
    {A : Actors P bits m} (ok : RawClass X A) :
    Interval.RawPlayer m q K e S X.Produced A :=
  ⟨ok.1,RawPolicy.Produced.limit ok.1,
    logs (A := fun z _ ↦ A z) (fun z _ ↦ ok.2 z) (fun _ ↦ Data.unchanged)⟩

theorem FlexClass.player {X : FlexPolicy P bits m q (height q) (Interval.widths m q) σ}
    {A : Derived.Actors P bits m q} (ok : FlexClass X A) :
    Interval.FlexPlayer m q K e S enc decode X.Produced A :=
  ⟨ok.1,FlexPolicy.Produced.limit ok.1,
    logs ok.2 (fun z ↦ Derived.transform (enc z) (decode z))⟩

theorem programs {allowed : Derived.Actors P bits m q → Prop}
    (ok : ∀ z, verify (C z).spec = true)
    (short : ∀ z, (C z).spec.limit ≤ q z + 1) (admit : allowed (Syntax.Program.actors C)) :
    Interval.FlexPlayer m q K e S enc decode allowed (Syntax.Program.actors C) :=
  ⟨admit, Syntax.Program.bounded C short, logs (checked C ok) _⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pm pq fixed small

theorem raw_main {X : RawPolicy P bits m q (height q) (Interval.widths m q) σ}
    (games : RawGames S len X e) (base : X.base e fill pad) (selected : X.menu (Interval.menus m q))
    {A : Actors P bits m} (ok : RawClass X A) :
    UniformSmall (advantage m q (height q) (positive q) K e S A) ∧
      Reliable m q (height q) (positive q) K e S A :=
  Interval.raw_main v pm pq fixed small
    (games.protocol pm pq (Interval.width_poly pm pq) base selected) ok.player

theorem flex_main {X : FlexPolicy P bits m q (height q) (Interval.widths m q) σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames S len X enc) (base : X.base enc fill pad) (selected : X.menu (Interval.menus m q))
    {A : Derived.Actors P bits m q} (ok : FlexClass X A) :
    UniformSmall (Derived.advantage m q (height q) (positive q) K e S A enc decode) ∧
      Derived.Reliable m q (height q) (positive q) K e S A enc decode :=
  Interval.flex_main parse v pm pq fixed small
    (games.protocol pm pq (Interval.width_poly pm pq) base selected) ok.player

omit pm in
theorem raw_secure {M : Nat}
    {X : RawPolicy P bits (fun _ ↦ M) q (height q) (Interval.widths (fun _ ↦ M) q) σ}
    (games : RawGames S len X e) (base : X.base e fill pad)
    (selected : X.menu (Interval.menus (fun _ ↦ M) q)) :
    let D := Wide.protocol q (height q) (positive q) K e S M
    D.experiment.Secure (RawClass X) ∧ ∀ B, RawClass X B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  Plain.secure_full fun _ ok ↦
    raw_main v (PolyBound.const M) pq fixed small games base selected ok

omit pm in
theorem flex_secure {M : Nat}
    {X : FlexPolicy P bits (fun _ ↦ M) q (height q) (Interval.widths (fun _ ↦ M) q) σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames S len X enc) (base : X.base enc fill pad)
    (selected : X.menu (Interval.menus (fun _ ↦ M) q)) :
    let D := Derived.family M q (height q) (positive q) K e S enc decode
    let ok := fun B ↦ FlexClass X (Derived.actors B)
    D.Secure ok ∧ ∀ B, ok B →
      (Derived.executions M q (height q) (positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  Derived.secure_full fun _ ok ↦
    flex_main v (PolyBound.const M) pq fixed small parse games base selected ok

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
