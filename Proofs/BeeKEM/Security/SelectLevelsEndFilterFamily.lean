module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

theorem fixed {m q : Nat} {Y : Type} {a : Strategy (User m) Y} (i : Target.Choice m q)
    {j : Nat} {v : Target.ViewState (User m)} (ok : Target.Fixed i j v a)
    (F : Test (User m)) (s : Observe.State (User m)) :
    Target.Fixed i j v (EndFilter.gate F s a) := by
  induction a generalizing j v s with
  | stop => trivial
  | ask req next ih =>
    rw [Target.Fixed] at ok
    rw [EndFilter.gate,Target.Fixed]
    exact ⟨ok.1,fun y ↦ ih y (ok.2 y) _⟩

abbrev Memory (m : Nat → Nat) (σ : Nat → Type) := fun z ↦ Observe.State (User (m z)) × σ z

def tagged (u : Spot.Test m q) (w : Nat → Nat) (T : Phase.Private.Tagged P bits m q σ r) :
    Phase.Private.Tagged P bits m q (Memory m σ) r :=
  fun z j ↦ ⟨EndFilter.marked (u.run z (w z)) (T z j).value,(T z j).steps+2⟩

def original (u : Spot.Test m q) (w : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory m σ) r :=
  fun z j ↦ ⟨EndFilter.machine (u.run z (w z)) (A z j).value,(A z j).steps+2⟩

variable {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_player (u : Spot.Test m q) (w : Nat → Nat) (j z : Nat) :
    flexPlayer (tagged u w T) j z =
      fun ids ↦ wrap (u.run z (w z)) (flexPlayer T j z ids) :=
  funext fun ids ↦ EndFilter.select (u.run z (w z)) (fix T j z) ids

theorem raw_player (u : Spot.Test m q) (w : Nat → Nat) (j z : Nat) :
    rawPlayer q (original u w A) j z =
      wrap (u.run z (w z)) (rawPlayer q A j z) :=
  EndFilter.realizes (u.run z (w z)) (fix A j z) (q z+1)

theorem flex_before (ok : Target.FlexBefore d T) (u : Spot.Test m q) (w : Nat → Nat) :
    Target.FlexBefore d (tagged u w T) := by
  intro z j ids
  rw [flex_player]
  exact fun y ↦ fixed _ (ok z j ids y) _ _

theorem raw_before (ok : Target.RawBefore d A) (u : Spot.Test m q) (w : Nat → Nat) :
    Target.RawBefore d (original u w A) := by
  intro z j
  rw [raw_player]
  exact fun y ↦ fixed _ (ok z j y) _ _

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) (u : Spot.Test m q)
    (pos : ∀ z, 1 ≤ w z) : FlexFast (tagged u w T) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  obtain ⟨b,pb,cost⟩ := u.cheap
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,EndFilter.price_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      EndFilter.fits (old z j) (cost z (w z) (pos z))⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) (u : Spot.Test m q)
    (pos : ∀ z, 1 ≤ w z) : RawFast q (original u w A) := by
  obtain ⟨⟨p,pp,start⟩,a,pa,old⟩ := ok
  obtain ⟨b,pb,cost⟩ := u.cheap
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,EndFilter.price_poly (pq.add (PolyBound.const 1)) pa pb,fun z j ↦
      EndFilter.within (old z j) (cost z (w z) (pos z))⟩

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
