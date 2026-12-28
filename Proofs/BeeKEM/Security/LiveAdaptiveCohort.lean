module

public import Proofs.BeeKEM.Security.LiveAdaptiveTraceAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Recovery.Choice (lead swap)

variable {n : Nat} [DecidableEq U]

def Covered (a b : U) (xs : List U) (A : Game.Player U (Response U P n)) : Prop :=
  ∀ pk, ∃ (j : Fin 2) (p : Nat) (watch : Watch) (s : Rules U P n),
    Observable (lead a b j) (lead b a j) xs p watch s ∧
    A (.inl (.ready pk)) = player (lead a b j) (lead b a j) xs p watch s (.inl (.ready pk))

theorem one (a b : U) (xs : List U) (p : Nat) (watch : Watch) {s : Rules U P n}
    (ok : Observable a b xs p watch s) : Covered a b xs (player a b xs p watch s) :=
  fun _ ↦ ⟨0, p, watch, s, ok, rfl⟩

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path Wide Wide.Select
open Broadcast.Family (plain grid plans)

variable {P : Nat → Suite} {bits m q : Nat → Nat}

local notation "M" => All.count m

structure Allowed (m q : Nat → Nat) (A : Derived.Actors P bits (All.count m) q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z + 1)
  behavior : ∀ z tag, Covered 0 (All.second (m z)) (All.guests (m z)) (A z tag)

namespace Allowed

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (All.count m z) (q z) (Varying.height q z)) (bits z))
    {A : Derived.Actors P bits (All.count m) q} (policy : Allowed m q A)

include policy

theorem logs : Neighborhood.Logs (Interval.Offsets.gapTests (grid m) q) K e S f A := by
  intro z k _
  apply ae_of_all
  intro x i y D tr score
  let t := Derived.tags x
  obtain ⟨j, p, watch, s, observable, eq⟩ := policy.behavior z t (D.initial x)
  let a := (0 : All.People (m z))
  let b := All.second (m z)
  let B := player (lead a b j) (lead b a j) (All.guests (m z)) p watch s
  let w := fun _ : Nat ↦ false
  have actual : tr = (D.derived (f z)).game.run B k w (x,y) :=
    congrArg ((D.derived (f z)).game.execute k (x,y) w 0
      ((D.derived (f z)).game.init k (x,y)).1) eq
  have trace : Outcome (D.publicInputs x) (lead a b j) (lead b a j) (All.guests (m z)) p watch tr := by
    rw [actual]
    exact derived D (f z) x y k w p watch s (swap (All.distinct (m z)) j) observable
  have ok := trace.covers (x := a) (y := b) (by unfold lead; split <;> simp) score
  rw [All.size] at ok
  exact ok

theorem interval : Neighborhood.Logs (Interval.tests M q) K e S f A :=
  (policy.logs K e S f).weaken fun _ _ _ _ hit ↦ Interval.Offsets.AllowsGap.good hit

theorem scope :
    ∀ z k, 1 ≤ k → Select.Scope (plans m q z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k :=
  Interval.Offsets.gap_scope (policy.logs K e S f) policy.limit

section Tagged

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    {allowed : Derived.Actors P bits (All.count m) q → Prop} (permit : allowed A)

include permit

theorem derived_bounded : DerivedOutput.Bounded (plans m q) K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.scope K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

theorem derived_interval : Interval.FlexPlayer (All.count m) q K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.interval K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

end Tagged

omit policy

section Raw

variable {B : Actors P bits (All.count m)} {allowed : Actors P bits (All.count m) → Prop}
    (ok : Allowed m q (plain q B)) (permit : allowed B)

include ok permit

theorem original_bounded : OriginalOutput.Bounded (plans m q) K e S allowed B := by
  refine ⟨permit, ?_, ok.scope K e S (fun _ ↦ Data.unchanged)⟩
  intro z
  obtain ⟨pk⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact ok.limit z (fun _ ↦ pk.1)

theorem original_interval : Interval.RawPlayer (All.count m) q K e S allowed B :=
  ⟨permit, (ok.original_bounded K e S permit).2.1, ok.interval K e S (fun _ ↦ Data.unchanged)⟩

end Raw

end Allowed

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
