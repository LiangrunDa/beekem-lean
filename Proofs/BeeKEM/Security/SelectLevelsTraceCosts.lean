module

public import Proofs.BeeKEM.Security.SelectLevelsTraceWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {k k' : Nat} {t : Transcript (User m)}

open Replay.Nearby (edits blank edits_blank active_mono)
open Replay.Ranked (Near origin pending base cost_volume)
open Cover (touched)

variable {i : Slot q} {hh : 0 < h} {M N : Profile m q} {R U : Nat}

theorem Contains.edits_le (le : Contains N M) (h : Nat) (i : Slot q)
    (t : Transcript (User m)) :
    (edits i t (blank m q h) M).card ≤ (edits i t (blank m q h) N).card := by
  rw [edits_blank,edits_blank]
  exact card_le_card (inter_subset_inter (Subset.refl _) (active_mono le.leaves))

theorem Contains.volume_le (le : Contains N M) (J : Finset (Slot q)) :
    Lineage.volume J M ≤ Lineage.volume J N :=
  prod_le_prod fun j _ ↦ max_le_max le_rfl (le.2 j)

def count (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (edits i t (blank m q h) (required hh i t)).card

def volume (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  Lineage.volume (touched i t.log).toRight (required hh i t)

def Fits (hh : 0 < h) (R U : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Feasible h i t ∧ count hh i t ≤ R ∧ volume hh i t ≤ U

instance decidableFits (hh : 0 < h) (R U : Nat) (i : Slot q) (t : Transcript (User m)) :
    Decidable (Fits hh R U i t) := by unfold Fits Feasible; infer_instance

theorem near_iff (hh : 0 < h) :
    Near (origin m q h) k R U i t ↔
      Fits hh R U i t ∧ (k : WithTop Nat) ≤ ceiling hh i t := by
  constructor
  · intro yes
    obtain ⟨ready,le⟩ := (full_iff_le hh).mp yes.full
    obtain ⟨b,M,v,top,high,few,paid⟩ := yes
    rw [base] at few
    rw [cost_volume _ _ b high] at paid
    have sub := least_required hh v top.ge
    exact ⟨⟨ready,(sub.edits_le h i t).trans few,(sub.volume_le _).trans paid⟩,le⟩
  rintro ⟨⟨ready,few,paid⟩,le⟩
  refine ⟨0,required hh i t,?_,required_deep ..,required_cap hh i t,?_,?_⟩
  · exact transfer (required_valid hh ready) (outside_iff.mpr le)
  · rw [base]
    exact few
  rw [cost_volume _ _ _ (required_cap hh i t)]
  exact paid

def threshold (hh : 0 < h) (R U : Nat) (i : Slot q) (t : Transcript (User m)) :=
  if Fits hh R U i t then ceiling hh i t else expiry (Profile.entire m q) t

theorem threshold_le (hh : 0 < h) (R U : Nat) (i : Slot q) (t : Transcript (User m)) :
    threshold hh R U i t ≤ ceiling hh i t := by
  rw [threshold]
  split
  · exact le_rfl
  exact entire_le ..

theorem threshold_mono (hh : 0 < h) (i : Slot q) (t : Transcript (User m))
    {R' U' : Nat} (radius : R ≤ R') (paid : U ≤ U') :
    threshold hh R U i t ≤ threshold hh R' U' i t := by
  by_cases fits : Fits hh R' U' i t
  · conv_rhs => rw [threshold,ite_eq_left fits]
    exact threshold_le ..
  have no : ¬ Fits hh R U i t :=
    fun ok ↦ fits ⟨ok.1,ok.2.1.trans radius,ok.2.2.trans paid⟩
  rw [threshold,threshold,ite_eq_right no,ite_eq_right fits]

theorem pending_iff (hh : 0 < h) :
    pending (origin m q h) k R U i t ↔
      Screen.Accept k i.val t ∧ threshold hh R U i t < (k : WithTop Nat) := by
  rw [pending,near_iff hh,outside_iff,threshold]
  apply and_congr_right
  intro _
  split
  · rename_i fits
    rw [and_iff_right fits,not_le,not_le]
    exact and_iff_left_of_imp fun lt ↦ (entire_le ..).trans_lt lt
  rename_i no
  simp only [no,false_and,not_false_eq_true,true_and,not_le]
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
