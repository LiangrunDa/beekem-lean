module

public import Proofs.BeeKEM.PPT.Frontier.FairRows

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace FairRows

variable {M Q k : Nat} {t : Transcript (User M)}

def encode (R : Mask M Q) : Bits (width M Q) :=
  Fin.addCases R.initial R.row

theorem flags_encode (R : Mask M Q) : flags M Q (encode R) = R := by
  have a : (fun x ↦ encode R (startIndex Q x)) = R.initial := by
    funext x
    exact Fin.addCases_left x
  have b : (fun i ↦ encode R (rowIndex M i)) = R.row := by
    funext i
    exact Fin.addCases_right i
  unfold flags
  rw [a,b]

def position (Q : Nat) : Query (User M) → Option (Fin (width M Q))
  | .create x _ | .add _ x _ | .compromise x _ => some (startIndex Q x)
  | .update _ e => some (rowIndex M (⟨min (e-1) Q,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Wide.Slot Q))
  | _ => none

def touched (Q : Nat) (qs : List (Query (User M))) : Finset (Fin (width M Q)) :=
  (qs.filterMap (position Q)).toFinset

theorem touched_le (Q : Nat) (qs : List (Query (User M))) : (touched Q qs).card ≤ qs.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem touched_update (i : Wide.Slot Q) (x : User M)
    (up : Query.update x (i.val+1) ∈ t.log) : rowIndex M i ∈ touched Q t.log := by
  apply List.mem_toFinset.mpr
  refine List.mem_filterMap.mpr ⟨_,up,?_⟩
  simp [position, min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem touched_initial (i : Wide.Slot Q) (x : User M) (need : RosterInitial t.dag t.log i x) :
    startIndex Q x ∈ touched Q t.log := by
  apply List.mem_toFinset.mpr
  obtain ⟨_,_,_,enter,_⟩ := need.1
  rcases enter with c | ⟨_,_,_,a⟩
  · exact List.mem_filterMap.mpr ⟨_,c,rfl⟩
  · exact List.mem_filterMap.mpr ⟨_,a,rfl⟩

theorem touched_compromise (Q : Nat) (x : User M) (s : View)
    (leak : Query.compromise x s ∈ t.log) : startIndex Q x ∈ touched Q t.log :=
  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,leak,rfl⟩)

theorem valid_of_touched {v w : Bits (width M Q)}
    (valid : ValidMask (Common.all M) k t (flags M Q v))
    (agree : ∀ i ∈ touched Q t.log, w i = v i) :
    ValidMask (Common.all M) k t (flags M Q w) := by
  have row (i : Wide.Slot Q) (x : User M) (up : Query.update x (i.val+1) ∈ t.log) :
      (flags M Q w).row i = (flags M Q v).row i := agree _ (touched_update (t := t) i x up)
  refine ⟨?_,?_,?_⟩
  · intro i hit
    obtain ⟨x,up⟩ := hit.2
    exact (row i x up).trans (valid.1 i hit)
  · intro i active
    constructor
    · intro x need
      obtain ⟨a,up,_⟩ := need.1
      have seen := (row i a up).symm.trans active
      exact (agree _ (touched_initial i x need)).trans ((valid.2.1 i seen).1 x need)
    · intro j need
      obtain ⟨a,x,up,_,_,prev,_⟩ := need.required
      have seen := (row i a up).symm.trans active
      exact (row j x prev).trans ((valid.2.1 i seen).2 j need)
  · intro x s leak
    obtain ⟨initial,issue⟩ := valid.2.2 x s leak
    exact ⟨fun active ↦ initial ((agree _ (touched_compromise (t := t) Q x s leak)).symm.trans active),
      fun i active present up ↦ issue i ((row i x up).symm.trans active) present up⟩

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
