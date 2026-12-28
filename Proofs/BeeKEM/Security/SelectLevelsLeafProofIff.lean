module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofGame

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

def FlexLeaves (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q),
    ∃ (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l : Nat),
      Nonempty (EditBudget q R) ∧
        ∀ a : Nat, ∃ b : Nat, LeafTests.FlexCheck hh S d s C R G r l a b

include pm pq in
omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_bands_leaves : FlexBands hh S m q ↔ FlexLeaves hh S m q := by
  constructor
  · intro yes d s
    obtain ⟨C,R,G,r,l,paid,all⟩ := yes d s
    refine ⟨C,R,G,r,l,paid,fun a ↦ ?_⟩
    obtain ⟨b,good⟩ := all a
    exact ⟨b,LeafTests.flex_of_gap good⟩
  intro yes d s
  obtain ⟨C,R,G,r,l,paid,all⟩ := yes d s
  refine ⟨C,R,LeafTests.groups pm pq G r l,r,l,paid,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all a
  exact ⟨b,LeafTests.flex_to_gap pm pq good⟩

include pm pq in
theorem flex_leaves_iff : FlexLeaves hh S m q ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ C R G r l, LeafTests.FlexCheck hh S d s C R G r l a b := by
  constructor
  · intro yes d s a
    obtain ⟨b,good⟩ := (flex_bands_iff pm pq).mp ((flex_bands_leaves pm pq).mpr yes) d s a
    exact ⟨b,fun C R G r l ↦ LeafTests.flex_of_gap (good C R G r l)⟩
  intro yes d s
  refine ⟨References.empty m q,_,Ancestry.groups pm pq,0,0,⟨EditBudget.fixed pq 0⟩,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := yes d s a
  exact ⟨b,good _ _ _ _ _⟩

def RawLeaves (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q),
    ∃ (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l : Nat),
      Nonempty (EditBudget q R) ∧
        ∀ a : Nat, ∃ b : Nat, LeafTests.RawCheck hh S d s C R G r l a b

include pm pq in
omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_bands_leaves : RawBands hh S m q ↔ RawLeaves hh S m q := by
  constructor
  · intro yes d s
    obtain ⟨C,R,G,r,l,paid,all⟩ := yes d s
    refine ⟨C,R,G,r,l,paid,fun a ↦ ?_⟩
    obtain ⟨b,good⟩ := all a
    exact ⟨b,LeafTests.raw_of_gap good⟩
  intro yes d s
  obtain ⟨C,R,G,r,l,paid,all⟩ := yes d s
  refine ⟨C,R,LeafTests.groups pm pq G r l,r,l,paid,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := all a
  exact ⟨b,LeafTests.raw_to_gap pm pq good⟩

include pm pq in
theorem raw_leaves_iff : RawLeaves hh S m q ↔
    ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat),
      ∃ b : Nat, ∀ C R G r l, LeafTests.RawCheck hh S d s C R G r l a b := by
  constructor
  · intro yes d s a
    obtain ⟨b,good⟩ := (raw_bands_iff pm pq).mp ((raw_bands_leaves pm pq).mpr yes) d s a
    exact ⟨b,fun C R G r l ↦ LeafTests.raw_of_gap (good C R G r l)⟩
  intro yes d s
  refine ⟨References.empty m q,_,Ancestry.groups pm pq,0,0,⟨EditBudget.fixed pq 0⟩,fun a ↦ ?_⟩
  obtain ⟨b,good⟩ := yes d s a
  exact ⟨b,good _ _ _ _ _⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
