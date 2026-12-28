module

public import Proofs.BeeKEM.Security.LiveRejoinMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

namespace Family

open Live.Wave MeasureTheory IdealSecret Batch.Path Wide Wide.Select
open Recovery.Choice (lead swap)

variable {P : Nat → Suite} {bits m d q : Nat → Nat} {R : Rounds d}

namespace Adaptive

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (All.count m z) (q z) (Varying.height q z)) (bits z))
    {A : Derived.Actors P bits (All.count m) q} (policy : Adaptive m q R A)

include policy

theorem logs : Neighborhood.Logs (Interval.Offsets.gapTests (options m R) q) K e S f A := by
  intro z k _
  apply ae_of_all
  intro x i y D tr score
  let t := Derived.tags x
  obtain ⟨j, u, p, r, watch, judge, eq⟩ := policy.behavior z t (D.initial x)
  let a := (0 : All.People (m z))
  let b := All.second (m z)
  let B := player (lead a b j) (lead b a j) (All.guests (m z)) p (R z u) r watch judge
  let w := fun _ : Nat ↦ false
  have actual : tr = (D.derived (f z)).game.run B k w (x,y) :=
    congrArg ((D.derived (f z)).game.execute k (x,y) w 0
      ((D.derived (f z)).game.init k (x,y)).1) eq
  have trace : Reached (lead a b j) (lead b a j) (All.guests (m z)) p (R z u) r watch tr.dag tr.log := by
    rw [actual]
    exact derived D (f z) k p (R z u) r watch (swap (All.distinct (m z)) j) w (x,y) judge
  have ok := Options.allows (rounds := R z) (j := u) (x := a) (y := b) trace
    (by unfold lead; split <;> simp) score
  rw [All.size] at ok
  exact ok

theorem scope :
    ∀ z k, 1 ≤ k → Select.Scope (plans m q R z k) (Varying.positive q z)
      (K z) (e z) (f z) (S z) (A z) k :=
  Interval.Offsets.gap_scope (policy.logs K e S f) policy.limit

theorem interval : Neighborhood.Logs (Interval.tests (All.count m) q) K e S f A :=
  (policy.logs K e S f).weaken fun _ _ _ _ hit ↦ Interval.Offsets.AllowsGap.good hit

section Tagged

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    {allowed : Derived.Actors P bits (All.count m) q → Prop} (permit : allowed A)

include permit

theorem derived_bounded : DerivedOutput.Bounded (plans m q R) K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.scope K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

theorem derived_interval : Interval.FlexPlayer (All.count m) q K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.interval K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

end Tagged

omit policy

section Raw

variable {B : Actors P bits (All.count m)} {allowed : Actors P bits (All.count m) → Prop}
    (ok : Adaptive m q R (plain q B)) (permit : allowed B)

include ok permit

theorem original_bounded : OriginalOutput.Bounded (plans m q R) K e S allowed B := by
  refine ⟨permit, ?_, ok.scope K e S (fun _ ↦ Data.unchanged)⟩
  intro z
  obtain ⟨pk⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact ok.limit z (fun _ ↦ pk.1)

theorem original_interval : Interval.RawPlayer (All.count m) q K e S allowed B :=
  ⟨permit, (ok.original_bounded K e S permit).2.1, ok.interval K e S (fun _ ↦ Data.unchanged)⟩

end Raw

end Adaptive

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
