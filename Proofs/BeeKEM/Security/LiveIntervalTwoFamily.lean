module

public import Proofs.BeeKEM.Security.LiveIntervalTwo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval.Offsets

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height)

variable (T : Grid m L) (q : Nat → Nat)

def gapTests : Neighborhood.Tests m q := fun z k ↦ (T z k).AllowsGap

variable {T q}

theorem gap_scope {f : ∀ z, Transform (Draw (P z) (m z) (q z) (height q z)) (bits z)}
    {A : Derived.Actors P bits m q} (ok : Neighborhood.Logs (gapTests T q) K e S f A)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1)) :
    ∀ z k, 1 ≤ k → Select.Scope (plans T q z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k := by
  intro z k hk
  apply Neighborhood.Checked.scope (C := (T z k).menu (q z)) _ (limit z) (Nat.lt_succ_self _)
  exact (ok z k hk).mono fun _ _ h ↦ AllowsGap.cover h k

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval.Offsets

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

namespace Family

open Live.Wave MeasureTheory IdealSecret Batch.Path Wide Wide.Select
open Recovery.Choice (lead swap)

variable {P : Nat → Suite} {bits m l h q : Nat → Nat}

def two (m : Nat → Nat) : Interval.Offsets.Grid (All.count m) (fun _ ↦ 2) :=
  fun z _ ↦ Interval.Offsets.either 0 (All.second (m z)) (m z+1)

abbrev pairPlans (m q : Nat → Nat) : Strategies (All.count m) q (fun _ ↦ 2) :=
  Interval.Offsets.plans (two m) q

namespace Adaptive

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (All.count m z) (q z) (Varying.height q z)) (bits z))
    {A : Derived.Actors P bits (All.count m) q} (policy : Adaptive m q A)

include policy

theorem logs_two : Neighborhood.Logs (Interval.Offsets.gapTests (two m) q) K e S f A := by
  intro z k _
  apply ae_of_all
  intro x i y D tr score
  let t := Derived.tags x
  obtain ⟨j, p, r, watch, judge, eq⟩ := policy.behavior z t (D.initial x)
  let a := (0 : All.People (m z))
  let b := All.second (m z)
  let B := player (lead a b j) (lead b a j) (All.guests (m z)) p r watch judge
  let w := fun _ : Nat ↦ false
  have actual : tr = (D.derived (f z)).game.run B k w (x,y) :=
    congrArg ((D.derived (f z)).game.execute k (x,y) w 0
      ((D.derived (f z)).game.init k (x,y)).1) eq
  have trace : Reached (lead a b j) (lead b a j) (All.guests (m z)) p r watch tr.dag tr.log := by
    rw [actual]
    exact derived D (f z) k p r watch (swap (All.distinct (m z)) j) w (x,y) judge
  have ok := trace.two (x := a) (y := b) (trace.marked rfl score)
    (by unfold lead; split <;> simp)
  rw [All.size] at ok
  exact ok

theorem two_scope :
    ∀ z k, 1 ≤ k → Select.Scope (pairPlans m q z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k :=
  Interval.Offsets.gap_scope (policy.logs_two K e S f) policy.limit

theorem derived_pair (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK)
    {allowed : Derived.Actors P bits (All.count m) q → Prop} (permit : allowed A) :
    DerivedOutput.Bounded (pairPlans m q) K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.two_scope K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

omit policy in
theorem original_pair {B : Actors P bits (All.count m)} {allowed : Actors P bits (All.count m) → Prop}
    (ok : Adaptive m q (plain q B)) (permit : allowed B) :
    OriginalOutput.Bounded (pairPlans m q) K e S allowed B :=
  ⟨permit, (ok.original_four K e S permit).2.1, ok.two_scope K e S (fun _ ↦ Data.unchanged)⟩

end Adaptive

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
