module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsPatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {α : Type} {F : α → Seed m q h}

open Levels.Retention (asProfile meet)
open Strata (flat above)

noncomputable def fixes (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (d r : Nat) :=
  listRows r (above hh i t d) fun j ↦
    (⟨(required hh i t).keep j,Nat.lt_succ_of_le (TracePlan.required_cap hh i t j)⟩ : Fin (h+1))

local notation "M₀" => required hh i t
local notation "D" => Evidence.byLog q h k t

theorem repaired (run : Replay.RealLog q hh k t)
    (few : (above hh i t d).card ≤ r) (ok : (D).Valid (encode i c)) :
    (D).Valid (encode i (repair (fixes hh i t d r) (limited d c))) := by
  let a : Fin (h+1) := ⟨min d h,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have low := Retention.valid_meet_zero ok ((Strata.flat_graded m q a).valid run)
    (Replay.Mixed.cap i c)
  have le := TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge
  have good := Retention.mandatory hh (TracePlan.full_of_valid ok (Replay.Mixed.deep i c).ge)
  apply (Density.serves_zero run).mp
  refine ⟨_,⟨Retention.valid_merge good.1 low,?_,?_⟩,?_⟩
  · change max ((M₀).keep i) (min ((encode i c).keep i) a.val) = h
    rw [good.2.1,Replay.Mixed.deep]
    omega
  · intro j
    change max ((M₀).keep j) (min ((encode i c).keep j) a.val) ≤ h
    exact max_le (good.2.2 j) ((min_le_left _ _).trans (Replay.Mixed.cap i c j))
  rw [RowBox.changes_eq,Density.agrees_iff]
  constructor
  · intro u _
    change c.1 u = ((M₀).initial u || (c.1 u && true))
    have imp : (M₀).initial u = true → c.1 u = true := le.1 u
    cases yes : (M₀).initial u
    · simp
    simp [imp yes]
  intro j mem
  have eq := (Density.encode_own i t c).2 j mem
  have bound := le.2 j
  have cap := Replay.Mixed.cap i c j
  change min h (max (min (c.2 j).val d) (extra (fixes hh i t d r) j)) =
    max ((M₀).keep j) (min ((encode i c).keep j) (min d h))
  rw [fixes,extra_rows few,eq]
  simp only [Strata.above,Lineage.higher,mem_filter,mem,true_and]
  split <;> omega

theorem repaired_dense [Fintype α] (run : Replay.RealLog q hh k t)
    (few : (above hh i t d).card ≤ r) (hit : Dense F B k 0 i t) :
    Dense (repair (fixes hh i t d r) ∘ limited d ∘ F) B k 0 i t := by
  refine le_trans hit (Nat.mul_le_mul_left B (card_le_card ?_))
  intro u mem
  exact (LayerCuts.accepted_iff run).mpr (repaired run few ((LayerCuts.accepted_iff run).mp mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
