module

public import Proofs.BeeKEM.Security.LiveGrowingMenuLaw
public import Proofs.BeeKEM.Security.NeighborhoodProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open MeasureTheory IdealSecret Batch.Path Wide Wide.Select Wide.Select.Neighborhood
open Recovery.Indexed (requestsBound)

variable {P : Nat → Suite} {bits m r : Nat → Nat}

local notation "M" => All.count m
local notation "Q" => requestsBound m r

def direct (m r : Nat → Nat) : Strategies (All.count m) (requestsBound m r) (fun _ ↦ 2) :=
  fun z k ↦ (choices 0 (All.second (m z)) (requestsBound m r z)).byRequired k

def centers (m r : Nat → Nat) : Meter.Menus (All.count m) (requestsBound m r) (fun _ ↦ 1) :=
  fun z _ ↦ center (All.count m z) (requestsBound m r z)

def checks (m r : Nat → Nat) : Tests (All.count m) (requestsBound m r) :=
  fun z k ↦ Found 0 (All.second (m z)) k

abbrev plainActor (r : Nat → Nat) (A : Actors P bits (All.count m)) :
    Derived.Actors P bits (All.count m) (requestsBound m r) := fun z _ ↦ A z

structure Adaptive (m r : Nat → Nat)
    (A : Derived.Actors P bits (All.count m) (requestsBound m r)) : Prop where
  limit : ∀ z t, Game.QueryBound (A z t) (requestsBound m r z + 1)
  behavior : ∀ z tag pk, ∃ j : Fin 2, ∃ guess,
    A z tag (.inl (.ready pk)) =
      Recovery.player (lead 0 (All.second (m z)) j) (lead (All.second (m z)) 0 j)
        (All.guests (m z)) (r z) guess (.inl (.ready pk))

namespace Adaptive

theorem dynamic (r : Nat → Nat) (pick : Picks P m) (guess : Guesses P bits m) :
    Adaptive m r (plainActor r (actors r pick guess)) :=
  ⟨fun z _ ↦ queries r pick guess z, fun z _ pk ↦ ⟨pick z pk, guess z (pick z pk), rfl⟩⟩

theorem dynamic_tag (pick : TaggedPicks P m r) (guess : TaggedGuesses P bits m r) :
    Adaptive m r (tagged pick guess) :=
  ⟨tag_queries pick guess, fun z t pk ↦ ⟨pick z t pk, guess z t (pick z t pk), rfl⟩⟩

theorem static (r : Nat → Nat) (guess : Recovery.Indexed.Judges P bits m) :
    Adaptive m r (plainActor r (Recovery.Indexed.actors r guess)) :=
  ⟨fun z _ ↦ Recovery.Indexed.queries r guess z, fun z _ _ ↦ ⟨0, guess z, rfl⟩⟩

theorem static_tag (guess : Recovery.Indexed.TaggedJudges P bits m r) :
    Adaptive m r (Recovery.Indexed.tagged guess) :=
  ⟨Recovery.Indexed.tag_queries guess, fun z t _ ↦ ⟨0, guess z t, rfl⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (All.count m z) (requestsBound m r z)
      (Varying.height (requestsBound m r) z)) (bits z))
    {A : Derived.Actors P bits (All.count m) (requestsBound m r)}
    (policy : Adaptive m r A)

include policy

theorem logs : Logs (checks m r) K e S f A := by
  intro z k _
  apply ae_of_all
  intro x i y D tr score
  let t := Derived.tags x
  obtain ⟨j, guess, eq⟩ := policy.behavior z t (D.initial x)
  let a := (0 : All.People (m z))
  let b := All.second (m z)
  let B := Recovery.player (lead a b j) (lead b a j) (All.guests (m z)) (r z) guess
  let w := fun _ : Nat ↦ false
  have actual : tr = (D.derived (f z)).game.run B k w (x,y) :=
    congrArg ((D.derived (f z)).game.execute k (x,y) w 0
      ((D.derived (f z)).game.init k (x,y)).1) eq
  rw [actual] at score ⊢
  have trace := branch_history D (f z) k (r z) w (x,y) (swap (All.distinct (m z)) j) guess
  exact trace.found (All.distinct (m z)) (trace.position (swap (All.distinct (m z)) j) score)

theorem prefix_logs : Logs (prefixTest M Q 2) K e S f A :=
  (policy.logs K e S f).weaken fun _ k i t found ↦ (covers_prefix 2 k i t).mp found.from_prefix

theorem center_logs : Logs (feasible (centers m r) 1) K e S f A :=
  (policy.logs K e S f).weaken fun _ k i t found ↦ (covers_iff _ 1 k i t).mp found.from_center

theorem direct_scope (z k : Nat) (pos : 1 ≤ k) :
    Select.Scope (direct m r z k) (Varying.positive Q z) (K z) (e z) (f z) (S z) (A z) k := by
  let C := choices 0 (All.second (m z)) (Q z)
  have ok : Neighborhood.Checked (Varying.positive Q z) (K z) (e z) (f z) (S z) (A z) k
      (C.CoversRequired k) :=
    (policy.logs K e S f z k pos).mono fun _ _ found ↦ found.direct
  exact ok.scope (policy.limit z) (Nat.lt_succ_self _)

section Exported

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    {allowed : Derived.Actors P bits (All.count m) (requestsBound m r) → Prop}
    (permit : allowed A)

include permit

theorem derived_bounded :
    DerivedOutput.Bounded (direct m r) K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.direct_scope K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

theorem derived_prefix : FlexPlayer (prefixes M Q) 2 K e S enc decode allowed A :=
  ⟨permit, policy.limit,
    (policy.prefix_logs K e S (fun z ↦ Derived.transform (enc z) (decode z))).prefixes⟩

theorem derived_center : FlexPlayer (centers m r) 1 K e S enc decode allowed A :=
  ⟨permit, policy.limit, policy.center_logs K e S (fun z ↦ Derived.transform (enc z) (decode z))⟩

end Exported

omit policy

section Original

variable {B : Actors P bits (All.count m)} {allowed : Actors P bits (All.count m) → Prop}
    (ok : Adaptive m r (plainActor r B)) (permit : allowed B)

include ok permit

theorem original_bounded :
    OriginalOutput.Bounded (direct m r) K e S allowed B := by
  refine ⟨permit, ?_, ok.direct_scope K e S (fun _ ↦ Data.unchanged)⟩
  intro z
  obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure (S z).pairs
  exact ok.limit z (fun _ ↦ p.1)

theorem original_prefix : RawPlayer (prefixes M Q) 2 K e S allowed B :=
  ⟨permit, (ok.original_bounded K e S permit).2.1,
    (ok.prefix_logs K e S (fun _ ↦ Data.unchanged)).prefixes⟩

theorem original_center : RawPlayer (centers m r) 1 K e S allowed B :=
  ⟨permit, (ok.original_bounded K e S permit).2.1, ok.center_logs K e S (fun _ ↦ Data.unchanged)⟩

end Original

end Adaptive

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
