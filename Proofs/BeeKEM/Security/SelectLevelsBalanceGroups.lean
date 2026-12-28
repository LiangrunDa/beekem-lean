module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceMissed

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

def ByGroups (d : Target.Selectors m q) (F : Spot.Score m) (p : PublicEvent m) :=
  ∀ G : Grouping m q, WindowSmall q (Spot.variation d p G F)

theorem ByGroups.total {F : Spot.Score m} {p : PublicEvent m} (ok : ByGroups d F p)
    (add : ∀ z k, Spot.Additive (F z k)) :
    WindowSmall q (fun z k ↦ F z k (p z k)) :=
  ((balanced_iff add d).mpr ok).total

theorem ByGroups.restrict {F : Spot.Score m} {p : PublicEvent m} (ok : ByGroups d F p)
    (add : ∀ z k, Spot.Additive (F z k)) (u : Spot.Test m q) :
    ByGroups d F (portion p u) :=
  (balanced_iff add d).mp (((balanced_iff add d).mpr ok).restrict u)

def accepted (m : Nat → Nat) : PublicEvent m := fun _ k ↦ Game.Accept k true

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

variable (pm : PolyBound m) (pq : PolyBound q) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (sparse : ActiveSparse S)

include pq in
theorem flex_accepted (secure : Target.FlexTest hh S m q) (T : FlexCase P bits m q) :
    ByGroups T.d (flexScore hh S T) (accepted m) := by
  apply (balanced_iff (flex_additive hh S T) T.d).mp
  intro b
  obtain ⟨ε,small,le⟩ := flex_all_windows pq secure T b
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

include pm pq room sparse in
theorem flex_by_groups (secure : Target.FlexTest hh S m q) (T : FlexCase P bits m q) (same : RealIff q (event u) p) :
    ByGroups T.d (flexScore hh S T) p :=
  (balanced_iff (flex_additive hh S T) T.d).mp
    (fun b ↦ flex_portion pm pq room sparse secure T same b)

include pm pq room sparse in
theorem flex_catalog (secure : Target.FlexTest hh S m q) (T : FlexCase P bits m q) (C : References m q) :
    ByGroups T.d (flexScore hh S T) (overdue T.d) ∧
    ByGroups T.d (flexScore hh S T) (Attention.missed T.d C) :=
  ⟨flex_by_groups pm pq room sparse secure T (overdue_iff pm pq T.d),
    flex_by_groups pm pq room sparse secure T (missed_iff pm pq T.d C)⟩

include pq in
theorem raw_accepted (secure : Target.RawTest hh S m q) (A : RawCase P bits m q) :
    ByGroups A.d (rawScore hh S A) (accepted m) := by
  apply (balanced_iff (raw_additive hh S A) A.d).mp
  intro b
  obtain ⟨ε,small,le⟩ := raw_all_windows pq secure A b
  exact ⟨ε,small,fun z k pos _ ↦ le z k pos⟩

include pm pq room sparse in
theorem raw_by_groups (secure : Target.RawTest hh S m q) (A : RawCase P bits m q) (same : RealIff q (event u) p) :
    ByGroups A.d (rawScore hh S A) p :=
  (balanced_iff (raw_additive hh S A) A.d).mp
    (fun b ↦ raw_portion pm pq room sparse secure A same b)

include pm pq room sparse in
theorem raw_catalog (secure : Target.RawTest hh S m q) (A : RawCase P bits m q) (C : References m q) :
    ByGroups A.d (rawScore hh S A) (overdue A.d) ∧
    ByGroups A.d (rawScore hh S A) (Attention.missed A.d C) :=
  ⟨raw_by_groups pm pq room sparse secure A (overdue_iff pm pq A.d),
    raw_by_groups pm pq room sparse secure A (missed_iff pm pq A.d C)⟩

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
