module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonColor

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

def colorable (L : Nat → Nat) : Prop :=
  ∀ z k, Adaptive.CommonBits.Coloring (G.pattern d z k) (relevant d p z k) (L z)

theorem colorable_iff : G.colorable d p L ↔ ∃ F : Tables N L, G.works d p F := by
  constructor
  · intro yes
    choose F ok using fun z k ↦ Adaptive.CommonBits.coloring_iff.mp (yes z k)
    exact ⟨F,ok⟩
  rintro ⟨F,ok⟩ z k
  exact Adaptive.CommonBits.coloring_iff.mpr ⟨F z k,ok z k⟩

theorem finite_colorable_iff :
    G.colorable d p L ↔ ∀ z k (J : Finset (Transcript (User (m z)))),
      (∀ x ∈ J, relevant d p z k x) →
      Adaptive.CommonBits.Coloring (G.pattern d z k) (· ∈ J) (L z) := by
  unfold colorable
  simp only [Adaptive.CommonBits.coloring_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ Adaptive.CommonBits.finite_test

theorem colorable_adequate (L : Nat → Nat) (pl : PolyBound L) :
    G.colorable d p L ↔ ∃ F : Tables N L, (G.expand pm pq pl d F).Adequate d p := by
  rw [G.colorable_iff d p]
  exact exists_congr fun F ↦ (G.expand_iff pm pq pl d p F).symm

theorem passes_iff : G.passes d p ↔ ∃ L, PolyBound L ∧ G.colorable d p L := by
  rw [← finite_iff,finite]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (G.colorable_iff d p).symm

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
