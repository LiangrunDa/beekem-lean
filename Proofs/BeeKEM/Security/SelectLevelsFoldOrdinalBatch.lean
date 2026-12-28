module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalPair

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

namespace ByOrdinal

open Adaptive.Ordinal (named alphabet compatible)
open Adaptive.CommonBits (shared test)

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (p : PublicEvent m) (B : Nat → Nat)

def size (m q : Nat → Nat) := fun z ↦ alphabet (m z) (q z)

def book : Codebook m q (size m q) where
  poly := (pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2))
  size _ := 1
  width := PolyBound.const 1
  code z _ _ := named (m z) (q z)
  fee := ⟨_,Adaptive.Ordinal.fee_poly pm pq,fun _ _ _ _ ↦ Adaptive.Ordinal.within _⟩

variable {z k : Nat}

theorem each_iff {t : Transcript (User (m z))} (good : relevant d p z k t) :
    (book pm pq).compatible d z k t ↔ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t := by
  have eq := Adaptive.Ordinal.consistent_iff good.2.2.1 good.2.2.2.2
  exact ⟨fun ⟨_,yes⟩ ↦ eq.mp yes,fun ok ↦ ⟨(0 : Fin 1),eq.mpr ok⟩⟩

def coherent (z k : Nat) (K : Finset (Transcript (User (m z)))) :=
  ∀ x ∈ K, ∀ y ∈ K, compatible (Varying.positive q z) k (d z).2.2.1 x y

theorem shared_iff {K : Finset (Transcript (User (m z)))}
    (yes : ∀ t ∈ K, relevant d p z k t) :
    Adaptive.CommonBits.shared ((book pm pq).pattern d z k) K ↔ coherent d z k K := by
  constructor
  · rintro ⟨f,ok⟩ x hx y hy
    have a := yes x hx
    have b := yes y hy
    exact (Adaptive.Ordinal.pair_iff a.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.2).mp
      (Adaptive.Ordinal.labels_agree.mp (ok ⟨x,hx⟩ ⟨y,hy⟩))
  intro all
  refine ⟨fun _ ↦ (0 : Fin 1),?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  have a := yes x hx
  have b := yes y hy
  exact Adaptive.Ordinal.labels_agree.mpr
    ((Adaptive.Ordinal.pair_iff a.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.2).mpr (all x hx y hy))

def batch (z k s : Nat) :=
  ∀ J : Finset (Transcript (User (m z))), (∀ t ∈ J, relevant d p z k t) → J.card = B z*s →
    ∃ K ⊆ J, s ≤ K.card ∧ coherent d z k K

theorem batch_iff (z k s : Nat) :
    test ((book pm pq).pattern d z k) (relevant d p z k) (B z) s ↔ batch d p B z k s := by
  apply forall_congr'
  intro J
  apply forall_congr'
  intro all
  apply forall_congr'
  intro _
  refine exists_congr fun K ↦ and_congr_right fun sub ↦ and_congr_right fun _ ↦ ?_
  exact shared_iff pm pq d p fun t mem ↦ all t (sub mem)

end ByOrdinal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
