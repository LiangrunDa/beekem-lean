module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalBatch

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

structure Criterion (d : Target.Selectors m q) (p : PublicEvent m) (B : Nat → Nat) : Prop where
  positive : ∀ z, 0 < B z
  full : ∀ z k t, relevant d p z k t → Cuts.Full (Varying.positive q z) k (d z).2.2.1 t
  large : ∀ z k, batch d p B z k (size m q z+2)

theorem criterion_iff : Criterion d p B ↔ (book pm pq).Batches d p B := by
  constructor
  · intro c
    exact ⟨c.positive,fun _ _ _ x ↦ (each_iff pm pq d p x).mpr (c.full _ _ _ x),
      fun z k ↦ (batch_iff pm pq d p B z k _).mpr (c.large z k)⟩
  intro c
  exact ⟨c.positive,fun _ _ _ x ↦ (each_iff pm pq d p x).mp (c.each _ _ _ x),
    fun z k ↦ (batch_iff pm pq d p B z k _).mp (c.batch z k)⟩

theorem finite_iff : (book pm pq).finite d p ↔ ∃ B, PolyBound B ∧ Criterion d p B := by
  rw [Codebook.finite_iff,Codebook.passes]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (criterion_iff pm pq d p _).symm

theorem all_lengths : (book pm pq).finite d p ↔
    (∀ z k t, relevant d p z k t → Cuts.Full (Varying.positive q z) k (d z).2.2.1 t) ∧
    ∃ B, PolyBound B ∧ (∀ z, 0 < B z) ∧ ∀ z k s, 0 < s → batch d p B z k s := by
  constructor
  · intro small
    obtain ⟨_,_,yes⟩ := (finite_iff pm pq d p).mp small
    obtain ⟨L,pl,F,valid⟩ := small
    refine ⟨yes.full,_,pl.add (PolyBound.const 1),fun _ ↦ Nat.succ_pos _,?_⟩
    intro z k s pos
    apply (batch_iff pm pq d p _ z k s).mp
    exact (valid.all (B := fun z ↦ L z+1) (fun _ ↦ Nat.succ_pos _)
      (fun _ ↦ Nat.le_succ _) z k).2 s pos
  rintro ⟨ok,B,pb,pos,all⟩
  exact (finite_iff pm pq d p).mpr ⟨B,pb,pos,ok,fun z k ↦ all z k _ (Nat.succ_pos _)⟩

namespace Criterion

variable {d p B} (c : Criterion d p B) (pb : PolyBound B)

include c in
theorem batches : (book pm pq).Batches d p B := (criterion_iff pm pq d p B).mp c

noncomputable def rules := (c.batches pm pq).rules pm pq pb

theorem adequate : (c.rules pm pq pb).Adequate d p := (c.batches pm pq).adequate pm pq pb

end Criterion

end ByOrdinal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
