module

public import Proofs.BeeKEM.Security.SelectLevelsPinnedWeight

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

structure Schedule (q : Nat → Nat) where
  win : Nat → Nat
  pos : ∀ z, 1 ≤ win z
  cap : ∀ z, win z ≤ q z+2

def Schedule.of (q : Nat → Nat) (w : Nat → Nat) (pos : ∀ z, 1 ≤ w z) : Schedule q :=
  ⟨fun z ↦ clipped q z (w z),fun z ↦ clipped_pos q z (pos z),fun z ↦ clipped_le q z _⟩

variable (pq : PolyBound q) (s : Schedule q)

def selectFlex (u : Spot.Test m q) (T : FlexCase P bits m q) : FlexCase P bits m q :=
  ⟨_,T.d,FinalTests.tagged u s.win T.player,
    FinalTests.flex_fast pq T.fast u s.pos,FinalTests.flex_before T.before u s.win⟩

def FlexOnly (u : Spot.Test m q) (T : FlexCase P bits m q) : Prop :=
  ∀ z j ids, wrap (u.run z (s.win z)) (flexPlayer T.player j z ids) = flexPlayer T.player j z ids

theorem flex_only (T : FlexCase P bits m q)
    (imp : ∀ z t, (u.run z (s.win z) t).value = true → (v.run z (s.win z) t).value = true) :
    FlexOnly s v (selectFlex pq s u T) := by
  intro z j ids
  simp only [selectFlex,FinalTests.flex_player]
  exact EndFilter.absorb (imp z) _

theorem flex_same (u : Spot.Test m q) (T : FlexCase P bits m q) :
    FlexOnly s u (selectFlex pq s u T) :=
  flex_only pq s T (fun _ _ ↦ id)

def selectRaw (u : Spot.Test m q) (A : RawCase P bits m q) : RawCase P bits m q :=
  ⟨_,A.d,FinalTests.original u s.win A.player,
    FinalTests.raw_fast pq A.fast u s.pos,FinalTests.raw_before A.before u s.win⟩

def RawOnly (u : Spot.Test m q) (A : RawCase P bits m q) : Prop :=
  ∀ z j, wrap (u.run z (s.win z)) (rawPlayer q A.player j z) = rawPlayer q A.player j z

theorem raw_only (A : RawCase P bits m q)
    (imp : ∀ z t, (u.run z (s.win z) t).value = true → (v.run z (s.win z) t).value = true) :
    RawOnly s v (selectRaw pq s u A) := by
  intro z j
  simp only [selectRaw,FinalTests.raw_player]
  exact EndFilter.absorb (imp z) _

theorem raw_same (u : Spot.Test m q) (A : RawCase P bits m q) :
    RawOnly s u (selectRaw pq s u A) :=
  raw_only pq s A (fun _ _ ↦ id)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
