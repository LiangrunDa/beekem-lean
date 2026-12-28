module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumMenu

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

variable (pm : PolyBound m) (pq : PolyBound q) (W : Law m) (d : Target.Selectors m q)

def Adequate (W : Law m) (d : Target.Selectors m q) : Prop :=
  ∀ a, ∃ (D : Source m q) (R : Nat) (L : Nat → Nat),
    PolyBound L ∧ Accuracy a (mass q W (rare D d R L))

def sample (pq : PolyBound q) (B : Rules m q) : Source m q where
  samples z _ := Option (Fin (B.size z))
  finite _ _ := inferInstance
  live _ _ := inferInstance
  item := Reach.lookup B
  fee := by
    obtain ⟨f,pf,fee⟩ := B.fee
    refine ⟨_,(pq.add (PolyBound.const 1)).add pf,?_⟩
    intro z k pos a t len views
    cases a with
    | none => exact Nat.le_add_right _ _
    | some i => exact (fee z k pos i t len views).trans (Nat.le_add_left _ _)

theorem sample_sub (B : Rules m q) (z k t)
    (yes : rare (sample pq B) d 0 B.size z k t) : B.gap d (Slice.clear d) z k t := by
  refine ⟨yes.1,?_⟩
  obtain ⟨_,_,run,_,hit⟩ := yes.1
  rintro ⟨j,covered⟩
  have pos : 0 < (hits (sample pq B) d 0 z k t).card := by
    apply Finset.card_pos.mpr
    refine ⟨some j,(hits_iff _ _ _).mpr ?_⟩
    exact ((RunBook.Repair.expense_zero (B.entry z k j) run hit).mpr covered).le
  have le := Nat.le_mul_of_pos_right (B.size z+1) pos
  apply yes.2.not_ge
  change Fintype.card (Option (Fin (B.size z))) ≤ _
  rwa [Fintype.card_option,Fintype.card_fin]

include pq in
theorem necessary (yes : Reach.Directories W d) : Adequate W d := by
  intro a
  obtain ⟨B,few⟩ := yes a
  exact ⟨sample pq B,0,B.size,B.poly,few.mono
    (mass_mono fun z k _ _ t ↦ sample_sub pq d B z k t)⟩

include pm pq in
theorem sufficient (yes : Adequate W d) : Reach.Directories W d := by
  intro a
  obtain ⟨D,R,L,pl,few⟩ := yes (a+1)
  have tiny := (small pm pq D d R W pl).accuracy (a+1)
  refine ⟨menu pm pq D d R W pl,(tiny.add few).mono ?_⟩
  intro z k _
  let j := clipped q z k
  rw [mass,(W z j).split _ (rich D d R L z j)]
  exact add_le_add le_rfl ((W z j).mono (fun t ↦ sub_rare pm pq D d R W pl z j t))

include pm pq in
theorem detectable_iff : Reach.Detectable W d ↔ Adequate W d :=
  (Reach.detectable_iff_local pq).trans ((Reach.local_iff_directories pq).trans
    ⟨necessary pq W d,sufficient pm pq W d⟩)

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
