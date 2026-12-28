module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonColorFamily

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

def groups (d : Target.Selectors m q) (p : PublicEvent m) (L : Nat → Nat) : Prop :=
  ∀ z k, ∃ color : Subtype (relevant d p z k) → Fin (L z),
    ∀ x y, color x = color y →
      compatible (Varying.positive q z) k (d z).2.2.1 x.val y.val

theorem groups_iff : groups d p L ↔ (book pm pq).colorable d p L := by
  constructor
  · intro all z k
    obtain ⟨color,free⟩ := all z k
    refine ⟨color,fun _ ↦ (0 : Fin 1),?_⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    exact Adaptive.Ordinal.labels_agree.mpr
      ((Adaptive.Ordinal.pair_iff a.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.2).mpr (free ⟨x,a⟩ ⟨y,b⟩ eq))
  intro all z k
  obtain ⟨color,_,free⟩ := all z k
  refine ⟨color,?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  exact (Adaptive.Ordinal.pair_iff a.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.2).mp
    (Adaptive.Ordinal.labels_agree.mp (free ⟨x,a⟩ ⟨y,b⟩ eq))

theorem groups_tables : groups d p L ↔
    ∃ F : Codebook.Tables (size m q) L, (book pm pq).works d p F :=
  (groups_iff pm pq d p).trans ((book pm pq).colorable_iff d p)

include pm pq in
theorem groups_batch :
    (∃ L, PolyBound L ∧ groups d p L) ↔ ∃ B, PolyBound B ∧ Criterion d p B := by
  rw [← finite_iff pm pq d p,Codebook.finite]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ groups_tables pm pq d p

end ByOrdinal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
