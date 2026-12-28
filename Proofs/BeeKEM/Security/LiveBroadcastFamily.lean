module

public import Proofs.BeeKEM.Security.LiveBroadcastDynamic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

namespace Family

open Live.Wave MeasureTheory IdealSecret Batch.Path Wide Wide.Select
open Recovery.Choice (lead swap)

variable {P : Nat → Suite} {bits m l h q : Nat → Nat}

abbrev budget (m l h : Nat → Nat) := fun z ↦ capacity (m z) (l z) (h z)

theorem polynomial (pm : PolyBound m) (pl : PolyBound l) (ph : PolyBound h) :
    PolyBound (budget m l h) := capacity_poly pm pl ph

local notation "M" => All.count m

abbrev Picks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

abbrev TaggedPicks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, (Wide.Slot (budget m l h z) → (P z).PK) →
    Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

def actors (pick : Picks P bits m l h) : Actors P bits M :=
  fun z ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z)

def tagged (pick : TaggedPicks P bits m l h) : Derived.Actors P bits M (budget m l h) :=
  fun z tag ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z tag)

abbrev plain (q : Nat → Nat) (A : Actors P bits M) :
    Derived.Actors P bits M q := fun z _ ↦ A z

structure Adaptive (m q : Nat → Nat) (A : Derived.Actors P bits (All.count m) q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z + 1)
  behavior : ∀ z tag pk, ∃ (j : Fin 2) (p r : Nat) (watch : Watch), ∃ guess,
    A z tag (.inl (.ready pk)) =
      player (lead 0 (All.second (m z)) j) (lead (All.second (m z)) 0 j)
        (All.guests (m z)) p r watch guess (.inl (.ready pk))

theorem adaptive (pick : Picks P bits m l h) :
    Adaptive m (budget m l h) (plain _ (actors pick)) := by
  constructor
  · intro z _
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z)
    rw [All.size] at lim
    exact lim
  · intro z _ pk
    let s := pick z pk
    exact ⟨s.side, s.p, s.r, s.watch, s.judge, rfl⟩

theorem adaptive_tag (pick : TaggedPicks P bits m l h) :
    Adaptive m (budget m l h) (tagged pick) := by
  constructor
  · intro z t
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z t)
    rw [All.size] at lim
    exact lim
  · intro z t pk
    let s := pick z t pk
    exact ⟨s.side, s.p, s.r, s.watch, s.judge, rfl⟩

abbrev widths (m : Nat → Nat) := fun z ↦ (half (m z)+1)*2

theorem width_poly (pm : PolyBound m) : PolyBound (widths m) := by
  obtain ⟨c, z, hc⟩ := pm.add (PolyBound.const 3)
  exact ⟨c, z, fun t ht ↦ (width (m t)).2.trans (hc t ht)⟩

def grid (m : Nat → Nat) : Interval.Offsets.Grid (All.count m) (widths m) :=
  fun z _ ↦ options 0 (All.second (m z)) (m z)

abbrev plans (m q : Nat → Nat) : Strategies (All.count m) q (widths m) :=
  Interval.Offsets.plans (grid m) q

namespace Adaptive

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (All.count m z) (q z) (Varying.height q z)) (bits z))
    {A : Derived.Actors P bits (All.count m) q} (policy : Adaptive m q A)

include policy

theorem logs : Neighborhood.Logs (Interval.Offsets.gapTests (grid m) q) K e S f A := by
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
  have trace : Reached (P z) (lead a b j) (lead b a j) (All.guests (m z)) p r watch tr.dag tr.log := by
    rw [actual]
    exact derived D (f z) k p r watch (swap (All.distinct (m z)) j) w (x,y) judge
  have ok := trace.allows (x := a) (y := b) (trace.position score)
    (by unfold lead; split <;> simp)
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
    (ok : Adaptive m q (plain q B)) (permit : allowed B)

include ok permit

theorem original_bounded : OriginalOutput.Bounded (plans m q) K e S allowed B := by
  refine ⟨permit, ?_, ok.scope K e S (fun _ ↦ Data.unchanged)⟩
  intro z
  obtain ⟨pk⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact ok.limit z (fun _ ↦ pk.1)

theorem original_interval : Interval.RawPlayer (All.count m) q K e S allowed B :=
  ⟨permit, (ok.original_bounded K e S permit).2.1, ok.interval K e S (fun _ ↦ Data.unchanged)⟩

end Raw

end Adaptive

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
