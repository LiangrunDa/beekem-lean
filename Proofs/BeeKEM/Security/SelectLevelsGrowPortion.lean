module

public import Proofs.BeeKEM.Security.SelectLevelsGrowReal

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

def both (u v : Spot.Test m q) : Spot.Test m q where
  run z k t := (u.run z k t).both (v.run z k t)
  cheap := by
    obtain ⟨a,pa,ha⟩ := u.cheap
    obtain ⟨b,pb,hb⟩ := v.cheap
    exact ⟨_,(pa.add pb).add (PolyBound.const 1),fun z k pos t len views ↦
      Nat.add_le_add_right (Nat.add_le_add (ha z k pos t len views) (hb z k pos t len views)) 1⟩

def portion (p : PublicEvent m) (u : Spot.Test m q) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ (u.run z k t).value = true

theorem portion_all (p : PublicEvent m) : portion p (Spot.always m q) = p := by
  funext z k t
  simp [portion,Spot.always]

theorem portion_iff {p : PublicEvent m} (same : RealIff q (event u) p) (v : Spot.Test m q) :
    RealIff q (event (both u v)) (portion p v) := by
  intro z k pos le t run
  rw [portion,← same z k pos le t run]
  simp only [event,EndFilter.scored,both,Cost.Tick.both_true,and_assoc]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (sparse : ActiveSparse S)
include pm pq room sparse

theorem flex_portion (secure : Target.FlexTest hh S m q) (T : FlexCase P bits m q)
    (same : RealIff q (event u) p) (b : Spot.Test m q) :
    WindowSmall q (flexEvent hh S T (portion p b)) := by
  have near := (portion_iff same b).flex_active (hh := hh) pm pq room sparse T
  rw [← window_iff,← near.iff_small,window_iff]
  obtain ⟨ε,small,le⟩ := flex_all_windows pq secure T (both u b)
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

theorem flex_late (secure : Target.FlexTest hh S m q) (T : FlexCase P bits m q) :
    WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  simpa only [portion_all] using
    flex_portion pm pq room sparse secure T (overdue_iff pm pq T.d) (Spot.always m q)

theorem raw_portion (secure : Target.RawTest hh S m q) (A : RawCase P bits m q)
    (same : RealIff q (event u) p) (b : Spot.Test m q) :
    WindowSmall q (rawEvent hh S A (portion p b)) := by
  have near := (portion_iff same b).raw_active (hh := hh) pm pq room sparse A
  rw [← window_iff,← near.iff_small,window_iff]
  obtain ⟨ε,small,le⟩ := raw_all_windows pq secure A (both u b)
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

theorem raw_late (secure : Target.RawTest hh S m q) (A : RawCase P bits m q) :
    WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  simpa only [portion_all] using
    raw_portion pm pq room sparse secure A (overdue_iff pm pq A.d) (Spot.always m q)

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
