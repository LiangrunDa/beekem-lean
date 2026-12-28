module

public import Proofs.BeeKEM.Security.SelectLevelsJournalBound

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q} {r : Nat}

theorem flex_holdout_spread {T : FlexCase P bits m q} (ok : FlexHoldout hh S s T a b)
    (le : r ≤ 2*b+3) : Spread s r T.d (flexLaw hh S T) := by
  intro z c
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.holdoutCheck_single (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (s.win z) (flexPlayer T.player 0 z) (S.S z)
    (height q z) (T.d z).2.2.1 (Attention.eligible T.d z (s.win z)) (ok z) le c

theorem flex_thin_validation (ok : FlexThin pm pq hh S) : FlexValidation pm pq hh S := by
  intro d s a
  obtain ⟨b,good⟩ := ok d s a
  refine ⟨b,fun T eq stay yes ↦ ?_⟩
  subst d
  exact good T rfl stay (flex_holdout_spread yes (by omega))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_universal (ok : FlexValidation pm pq hh S) (d : Target.Selectors m q)
    (s : Schedule q) (a : Nat) :
    ∃ b : Nat, ∀ (C : References m q) (G : Grouping m q),
      FlexTrial pm pq hh S s d C G a b := by
  obtain ⟨b,good⟩ := ok d s a
  refine ⟨b,fun _ _ j T eq stay yes ↦ ?_⟩
  subst d
  exact good T rfl (flex_region pm pq T j stay) yes

theorem flex_thin_iff : FlexThin pm pq hh S ↔ FlexRegional pm pq hh S := by
  refine ⟨fun ok d s ↦ ?_,flex_regional_thin pm pq⟩
  refine ⟨References.empty m q,Ancestry.groups pm pq,fun a ↦ ?_⟩
  obtain ⟨b,all⟩ := flex_universal pm pq (flex_thin_validation pm pq ok) d s a
  exact ⟨b,all _ _⟩

theorem flex_universal_iff : FlexRegional pm pq hh S ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ (C : References m q) (G : Grouping m q), FlexTrial pm pq hh S s d C G a b := by
  refine ⟨fun ok ↦ flex_universal pm pq
    (flex_thin_validation pm pq (flex_regional_thin pm pq ok)),?_⟩
  intro all d s
  refine ⟨References.empty m q,Ancestry.groups pm pq,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all d s a
  exact ⟨b,good _ _⟩

theorem raw_holdout_spread {A : RawCase P bits m q} (ok : RawHoldout hh S s A a b)
    (le : r ≤ 2*b+3) : Spread s r A.d (rawLaw hh S A) := by
  intro z c
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.holdoutCheck_single (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (s.win z) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (height q z) (A.d z).2.2.1 (Attention.eligible A.d z (s.win z)) (ok z) le c

theorem raw_thin_validation (ok : RawThin pm pq hh S) : RawValidation pm pq hh S := by
  intro d s a
  obtain ⟨b,good⟩ := ok d s a
  refine ⟨b,fun A eq stay yes ↦ ?_⟩
  subst d
  exact good A rfl stay (raw_holdout_spread yes (by omega))

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_universal (ok : RawValidation pm pq hh S) (d : Target.Selectors m q)
    (s : Schedule q) (a : Nat) :
    ∃ b : Nat, ∀ (C : References m q) (G : Grouping m q),
      RawTrial pm pq hh S s d C G a b := by
  obtain ⟨b,good⟩ := ok d s a
  refine ⟨b,fun _ _ j A eq stay yes ↦ ?_⟩
  subst d
  exact good A rfl (raw_region pm pq A j stay) yes

theorem raw_thin_iff : RawThin pm pq hh S ↔ RawRegional pm pq hh S := by
  refine ⟨fun ok d s ↦ ?_,raw_regional_thin pm pq⟩
  refine ⟨References.empty m q,Ancestry.groups pm pq,fun a ↦ ?_⟩
  obtain ⟨b,all⟩ := raw_universal pm pq (raw_thin_validation pm pq ok) d s a
  exact ⟨b,all _ _⟩

theorem raw_universal_iff : RawRegional pm pq hh S ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ (C : References m q) (G : Grouping m q), RawTrial pm pq hh S s d C G a b := by
  refine ⟨fun ok ↦ raw_universal pm pq
    (raw_thin_validation pm pq (raw_regional_thin pm pq ok)),?_⟩
  intro all d s
  refine ⟨References.empty m q,Ancestry.groups pm pq,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all d s a
  exact ⟨b,good _ _⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
