module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret SingleChallenge
open Recovery.Choice (lead swap)

variable {U : Type} {P : Suite}

section Dynamic

variable {Ω : Type} {n l h : Nat} [DecidableEq U] {a b : U} {xs : List U}

structure Script (U : Type) (P : Suite) (n l h : Nat) where
  side : Fin 2
  p : Fin (l+1)
  watch : Watch
  policy : Rules U P n h

abbrev Pick (U : Type) (P : Suite) (n l h : Nat) := (U → P.PK) → Script U P n l h

def branch (a b : U) (xs : List U) (s : Script U P n l h) :=
  player (lead a b s.side) (lead b a s.side) xs s.p s.watch s.policy

def dynamic (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.Player U (Archive.Response U P n)
  | .inl (.ready table) => branch a b xs (pick table) (.inl (.ready table))
  | _ => .stop false

theorem branch_bound (a b : U) (xs : List U) (s : Script U P n l h) :
    Game.QueryBound (branch a b xs s) (Broadcast.capacity xs.length l h + 1) := by
  apply (bound (lead a b s.side) (lead b a s.side) xs s.p s.watch s.policy).mono
  unfold Broadcast.capacity
  omega

theorem dynamic_bound (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.QueryBound (dynamic a b xs pick) (Broadcast.capacity xs.length l h + 1) := by
  intro reply
  unfold dynamic
  split
  · exact branch_bound _ _ _ _ _
  · trivial

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup) (pick : Pick U P n l h)

include good

theorem dynamic_derived :
    let s := pick (D.initial ω.1)
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    Outcome (D.publicInputs ω.1) k (output D f ω.1) ω.2 w (lead a b s.side) (lead b a s.side) xs s.p s.watch s.policy t := by
  intro s _
  exact derived k ω.2 w s.p s.watch s.policy D f ω.1 (swap good s.side)

theorem dynamic_original :
    let s := pick (D.initial ω.1)
    let t := D.controller.source.game.run (dynamic a b xs pick) k w ω
    Outcome (D.publicInputs ω.1) k (D.rootOutput ω.1) ω.2 w (lead a b s.side) (lead b a s.side) xs s.p s.watch s.policy t := by
  rw [← D.original]
  exact dynamic_derived D Data.unchanged k w ω good pick

end Dynamic

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path Wide Wide.Select
open Broadcast.Family (plain grid plans)

variable {P : Nat → Suite} {bits m l h q : Nat → Nat}

local notation "M" => All.count m

abbrev Picks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

abbrev TaggedPicks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, (Wide.Slot (Broadcast.Family.budget m l h z) → (P z).PK) →
    Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

def actors (pick : Picks P bits m l h) : Actors P bits M :=
  fun z ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z)

def tagged (pick : TaggedPicks P bits m l h) : Derived.Actors P bits M (Broadcast.Family.budget m l h) :=
  fun z tag ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z tag)

structure Allowed (m q : Nat → Nat) (A : Derived.Actors P bits (All.count m) q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z + 1)
  behavior : ∀ z tag pk, ∃ (j : Fin 2) (p h : Nat) (watch : Watch)
      (s : Rules (All.People (m z)) (P z) (bits z) h),
    A z tag (.inl (.ready pk)) =
      player (lead 0 (All.second (m z)) j) (lead (All.second (m z)) 0 j)
        (All.guests (m z)) p watch s (.inl (.ready pk))

theorem adaptive (pick : Picks P bits m l h) :
    Allowed m (Broadcast.Family.budget m l h) (plain _ (actors pick)) := by
  constructor
  · intro z _
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z)
    rw [All.size] at lim
    exact lim
  · intro z _ pk
    let s := pick z pk
    exact ⟨s.side, s.p, h z, s.watch, s.policy, rfl⟩

theorem adaptive_tag (pick : TaggedPicks P bits m l h) :
    Allowed m (Broadcast.Family.budget m l h) (tagged pick) := by
  constructor
  · intro z t
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z t)
    rw [All.size] at lim
    exact lim
  · intro z t pk
    let s := pick z t pk
    exact ⟨s.side, s.p, h z, s.watch, s.policy, rfl⟩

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
  obtain ⟨j, p, h, watch, s, eq⟩ := policy.behavior z t (D.initial x)
  let a := (0 : All.People (m z))
  let b := All.second (m z)
  let B := player (lead a b j) (lead b a j) (All.guests (m z)) p watch s
  let w := fun _ : Nat ↦ false
  have actual : tr = (D.derived (f z)).game.run B k w (x,y) :=
    congrArg ((D.derived (f z)).game.execute k (x,y) w 0
      ((D.derived (f z)).game.init k (x,y)).1) eq
  have trace : Outcome (D.publicInputs x) k (output D (f z) x) y w
      (lead a b j) (lead b a j) (All.guests (m z)) p watch s tr := by
    rw [actual]
    exact derived k y w p watch s D (f z) x (swap (All.distinct (m z)) j)
  obtain ⟨_, _, complete, _⟩ := trace
  have ok := complete.valid.covers (x := a) (y := b) (by unfold lead; split <;> simp) score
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

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
