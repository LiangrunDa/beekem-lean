module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonExpand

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

open Varying (height poly_height)
open Registration

namespace Codebook

variable (G : Codebook m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

open Adaptive.CommonBits (BitsAt Pattern serves possible shared test width)
open PartialCover (Directory)

variable (p : PublicEvent m) {B : Nat → Nat}

structure Batches (G : Codebook m q N) (d : Target.Selectors m q) (p : PublicEvent m)
    (B : Nat → Nat) : Prop where
  positive : ∀ z, 0 < B z
  each : ∀ z k t, relevant d p z k t → G.compatible d z k t
  batch : ∀ z k, test (G.pattern d z k) (relevant d p z k) (B z) (N z+2)

def bounded (B : Nat → Nat) := fun z ↦ Adaptive.CommonBits.width (N z) (G.size z) (B z)

theorem bounded_poly (pb : PolyBound B) : PolyBound (G.bounded B) :=
  Adaptive.CommonBits.width_poly G.poly G.width pb

def finite : Prop := ∃ L, PolyBound L ∧ ∃ F : Tables N L, G.works d p F

def passes : Prop := ∃ B, PolyBound B ∧ G.Batches d p B

variable {G d p}

namespace Batches

variable (H : G.Batches d p B)
include H

theorem directory (z k : Nat) :
    PartialCover.Directory (relevant d p z k) (serves (G.pattern d z k)) (G.bounded B z) :=
  Adaptive.CommonBits.directory (H.positive z) (H.each z k) (H.batch z k)

noncomputable def tables (H : G.Batches d p B) : Tables N (G.bounded B) :=
  fun z k ↦ Classical.choose (H.directory z k)

theorem works : G.works d p H.tables :=
  fun z k ↦ Classical.choose_spec (H.directory z k)

theorem finite (pb : PolyBound B) : G.finite d p :=
  ⟨_,G.bounded_poly pb,H.tables,H.works⟩

end Batches

variable {F : Tables N L}

theorem works.all (yes : G.works d p F) (pos : ∀ z, 0 < B z) (le : ∀ z, L z ≤ B z)
    (z k : Nat) : (∀ t, relevant d p z k t → G.compatible d z k t) ∧
      ∀ s, 0 < s → test (G.pattern d z k) (relevant d p z k) (B z) s :=
  Adaptive.CommonBits.of_directory (f := G.pattern d z k) (p := relevant d p z k)
    ⟨F z k,yes z k⟩ (pos z) (le z)

theorem works.batches (yes : G.works d p F) :
    G.Batches d p (fun z ↦ L z+1) :=
  ⟨fun _ ↦ Nat.succ_pos _,fun z k ↦
    (yes.all (B := fun z ↦ L z+1) (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.le_succ _) z k).1,
    fun z k ↦ (yes.all (B := fun z ↦ L z+1) (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.le_succ _)
      z k).2 _ (Nat.succ_pos _)⟩

theorem finite_iff : G.finite d p ↔ G.passes d p := by
  constructor
  · rintro ⟨_,pl,_,valid⟩
    exact ⟨_,pl.add (PolyBound.const 1),valid.batches⟩
  rintro ⟨_,pb,H⟩
  exact H.finite pb

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
