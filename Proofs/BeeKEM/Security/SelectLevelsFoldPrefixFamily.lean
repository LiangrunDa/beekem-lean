module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixRado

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

variable (B : Rules m q) (d : Target.Selectors m q) (p : PublicEvent m)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)

structure Tables (B : Rules m q) (L : Nat → Nat) where
  get : ∀ z, Nat → Fin (B.size z) → Adaptive.Prefix.Patch (m z) (q z)
  limited : ∀ z k w, (get z k w).Small (L z)

namespace Tables

variable {B} (D : Tables B L)

def rules : Rules m q where
  size := B.size
  poly := B.poly
  entry z k w := (D.get z k w).policy (B.entry z k w) (d z).2.2.1
  read z k w := (D.get z k w).reader (B.read z k w) (d z).2.2.1
  fee := by
    obtain ⟨v,pv,fast⟩ := B.fee
    exact ⟨_,Adaptive.Prefix.Patch.fee_poly pm pq pl pv,fun z k pos w ↦
      Adaptive.Prefix.Patch.steps _ (D.limited z k w) (fast z k pos w) _⟩

theorem adequate_iff : (D.rules d pm pq pl).Adequate d p ↔
    ∀ z k t, relevant d p z k t → ∃ w, Covers
      (((D.get z k w).policy (B.entry z k w) (d z).2.2.1).atLog t)
        (Varying.positive q z) k (d z).2.2.1 t := by
  constructor
  · rintro ok z k t ⟨pos,le,run,yes,hit⟩
    exact ok z k pos le t run hit yes
  exact fun ok z k pos le t run hit yes ↦ ok z k t ⟨pos,le,run,yes,hit⟩

end Tables

def Colored (L : Nat → Nat) : Prop :=
  ∀ z k, Adaptive.Prefix.Groups (Varying.positive q z) k (d z).2.2.1 (B.entry z k) (relevant d p z k) (L z)

def FiniteTest (L : Nat → Nat) : Prop :=
  ∀ z k, Adaptive.Prefix.Batches (Varying.positive q z) k (d z).2.2.1 (B.entry z k) (relevant d p z k) (L z)

theorem real (z k) :
    Adaptive.Prefix.Real (Varying.positive q z) k (d z).2.2.1 (relevant d p z k) :=
  fun _ x ↦ ⟨x.2.2.1,x.2.2.2.2⟩

theorem colored_iff : Colored B d p L ↔ FiniteTest B d p L :=
  forall_congr' fun z ↦ forall_congr' fun k ↦ Adaptive.Prefix.groups_finite (real d p z k)

theorem finite_iff : FiniteTest B d p L ↔ ∃ D : Tables B L, (D.rules d pm pq pl).Adequate d p := by
  constructor
  · intro yes
    have existsTables : ∀ z k, Adaptive.Prefix.Directory (Varying.positive q z) k (d z).2.2.1
        (B.entry z k) (relevant d p z k) (L z) :=
      fun z k ↦ (Adaptive.Prefix.finite_iff (real d p z k)).mpr (yes z k)
    unfold Adaptive.Prefix.Directory at existsTables
    choose D small ok using existsTables
    exact ⟨⟨D,small⟩,(Tables.adequate_iff d p pm pq pl _).mpr ok⟩
  rintro ⟨D,ok⟩ z k
  exact (Adaptive.Prefix.finite_iff (real d p z k)).mp
    ⟨D.get z k,D.limited z k,(D.adequate_iff d p pm pq pl).mp ok z k⟩

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
