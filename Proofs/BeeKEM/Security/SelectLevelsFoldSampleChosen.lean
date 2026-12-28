module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleStudy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

namespace Study

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (E : Study P bits m q h) (B : Rules m q) (p : PublicEvent m)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

def Frequent (L : Nat → Nat) := Scheme.Frequent (E.tests hh S B p L)

def Often (L : Nat → Nat) := Scheme.Often (E.tests hh S B p L)

def Rare (L : Nat → Nat) := Scheme.Rare (E.tests hh S B p L)

def Enough (L : Nat → Nat) :=
  ∃ D : Tables B L, SmallOn bits (E.weight hh S (E.failure B p D))

noncomputable def chosen (L : Nat → Nat) : Tables B L where
  get z k := ((E.panel hh S B p L z k).pick z).val
  limited z k := ((E.panel hh S B p L z k).pick z).property

theorem mass_iff (D : Tables B L) :
    SmallOn bits (E.weight hh S (E.failure B p D)) ↔ UniformSmall (E.loss hh S B p D) :=
  ⟨fun a ↦ (UniformSmall.add a a).mono fun z k _ ↦ (E.compare hh S B p D z k).2,
    fun b ↦ b.mono fun z k _ ↦ (E.compare hh S B p D z k).1⟩

theorem chosen_small (yes : E.Often hh S B p L) :
    SmallOn bits (E.weight hh S (E.failure B p (E.chosen hh S B p L))) :=
  (E.mass_iff hh S B p _).mpr (Scheme.Often.small yes)

theorem rare_of (yes : E.Enough hh S B p L) : E.Rare hh S B p L := by
  obtain ⟨D,ok⟩ := yes
  apply Scheme.Possible.rare
  let f (z k : Nat) : Adaptive.Learning.Directory (m z) (q z) (B.size z) (L z) :=
    ⟨D.get z (clipped q z k),D.limited z (clipped q z k)⟩
  exact ⟨f,(E.mass_iff hh S B p D).mp ok⟩

include pm pq pl

theorem often_of (yes : E.Frequent hh S B p L) : E.Often hh S B p L :=
  Scheme.Frequent.often yes (Adaptive.Learning.slots_poly pq B.poly pl)
    (Adaptive.Learning.bits_poly pm pq B.poly pl)

theorem frequent_iff : E.Frequent hh S B p L ↔ E.Enough hh S B p L :=
  ⟨fun yes ↦ ⟨_,E.chosen_small hh S B p (E.often_of hh S B p pm pq pl yes)⟩,
    fun yes ↦ Scheme.Rare.frequent (E.rare_of hh S B p yes)⟩

theorem rare_iff : E.Rare hh S B p L ↔ E.Often hh S B p L :=
  ⟨fun yes ↦ E.often_of hh S B p pm pq pl (Scheme.Rare.frequent yes),
    fun yes ↦ E.rare_of hh S B p ⟨_,E.chosen_small hh S B p yes⟩⟩

end Study

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
