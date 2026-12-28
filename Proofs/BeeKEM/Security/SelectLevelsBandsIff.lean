module

public import Proofs.BeeKEM.Security.SelectLevelsBandsCheck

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

open Gap

def FlexBands (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q),
    ∃ (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l : Nat),
      Nonempty (EditBudget q R) ∧
        ∀ a : Nat, ∃ b : Nat, Gap.FlexCheck hh S d s C R G r l a b

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_regional_of_bands (yes : FlexBands hh S m q) : FlexRegional pm pq hh S := by
  intro d s
  obtain ⟨C,R,G,r,l,⟨D⟩,check⟩ := yes d s
  refine ⟨Gap.catalog pm pq D C r l,Gap.groups pm pq G r l,fun a ↦ ?_⟩
  obtain ⟨b,all⟩ := check a
  refine ⟨b,fun j T eq stay low ↦ ?_⟩
  subst d
  exact all (Gap.decode pm pq j) T rfl (Gap.flex_marked pm pq D s j T stay) low

include pm pq in
theorem flex_bands_iff : FlexBands hh S m q ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ C R G r l, Gap.FlexCheck hh S d s C R G r l a b := by
  refine ⟨fun yes ↦ Gap.flex_universal_check pm pq
    (flex_regional_thin pm pq (flex_regional_of_bands pm pq yes)),?_⟩
  intro all d s
  refine ⟨References.empty m q,_,Ancestry.groups pm pq,0,0,⟨EditBudget.fixed pq 0⟩,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all d s a
  exact ⟨b,good _ _ _ _ _⟩

theorem flex_thin_bands : FlexThin pm pq hh S ↔ FlexBands hh S m q :=
  ⟨fun ok ↦ (flex_bands_iff pm pq).mpr (Gap.flex_universal_check pm pq ok),
    fun ok ↦ flex_regional_thin pm pq (flex_regional_of_bands pm pq ok)⟩

def RawBands (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q),
    ∃ (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l : Nat),
      Nonempty (EditBudget q R) ∧
        ∀ a : Nat, ∃ b : Nat, Gap.RawCheck hh S d s C R G r l a b

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_regional_of_bands (yes : RawBands hh S m q) : RawRegional pm pq hh S := by
  intro d s
  obtain ⟨C,R,G,r,l,⟨D⟩,check⟩ := yes d s
  refine ⟨Gap.catalog pm pq D C r l,Gap.groups pm pq G r l,fun a ↦ ?_⟩
  obtain ⟨b,all⟩ := check a
  refine ⟨b,fun j A eq stay low ↦ ?_⟩
  subst d
  exact all (Gap.decode pm pq j) A rfl (Gap.raw_marked pm pq D s j A stay) low

include pm pq in
theorem raw_bands_iff : RawBands hh S m q ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ C R G r l, Gap.RawCheck hh S d s C R G r l a b := by
  refine ⟨fun yes ↦ Gap.raw_universal_check pm pq
    (raw_regional_thin pm pq (raw_regional_of_bands pm pq yes)),?_⟩
  intro all d s
  refine ⟨References.empty m q,_,Ancestry.groups pm pq,0,0,⟨EditBudget.fixed pq 0⟩,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all d s a
  exact ⟨b,good _ _ _ _ _⟩

theorem raw_thin_bands : RawThin pm pq hh S ↔ RawBands hh S m q :=
  ⟨fun ok ↦ (raw_bands_iff pm pq).mpr (Gap.raw_universal_check pm pq ok),
    fun ok ↦ raw_regional_thin pm pq (raw_regional_of_bands pm pq ok)⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
