module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonSize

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

def pattern (z k : Nat) (t : Transcript (User (m z))) :
    Pattern (N z) (G.size z) :=
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  fun w ↦ ((G.code z k w).invert hh k i t,(G.code z k w).keep hh k i t)

abbrev Tables (N L : Nat → Nat) := ∀ z, Nat → Fin (L z) → BitsAt (N z)

variable (F : Tables N L)

def expand (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) (F : Tables N L) (G : Codebook m q N) : Rules m q where
  size z := G.size z * L z
  poly := G.width.mul pl
  entry z k x :=
    let w : Fin (G.size z) × Fin (L z) := finProdFinEquiv.symm x
    (G.code z k w.1).policy (d z).2.2.1 (F z k w.2)
  read z k x :=
    let w : Fin (G.size z) × Fin (L z) := finProdFinEquiv.symm x
    (G.code z k w.1).reader (d z).2.2.1 (F z k w.2)
  fee := by
    obtain ⟨p,pp,fast⟩ := G.fee
    refine ⟨_,Encoder.fee_poly pm pq G.poly pp,?_⟩
    intro z k pos _
    exact Encoder.steps _ _ _ (fast z k pos _)

theorem pattern_iff {z k : Nat} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    (G.expand pm pq pl d F).covers d z k t ↔
      ∃ j, serves (G.pattern d z k) (F z k j) t := by
  unfold Rules.covers
  simp only [expand]
  rw [← finProdFinEquiv.exists_congr_right,Prod.exists]
  simp only [Equiv.symm_apply_apply,Encoder.covered_iff _ _ _ _ _ _ run hit]
  exact exists_comm

def works := ∀ z k t, relevant d p z k t → ∃ j, serves (G.pattern d z k) (F z k j) t

theorem expand_iff : (G.expand pm pq pl d F).Adequate d p ↔ G.works d p F := by
  constructor
  · rintro ok z k t ⟨pos,le,run,yes,hit⟩
    exact (G.pattern_iff pm pq pl d F run hit).mp (ok z k pos le t run hit yes)
  intro ok z k pos le t run hit yes
  exact (G.pattern_iff pm pq pl d F run hit).mpr (ok z k t ⟨pos,le,run,yes,hit⟩)

theorem filter_expand :
    G.expand pm pq (FilterBook.count_poly G.poly pl) d
        (fun z _ ↦ FilterBook.book (N z) (L z)) = G.rules pm pq pl d := rfl

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
