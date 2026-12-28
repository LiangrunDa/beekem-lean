module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Renewal
open Cuts (Full price)
open TracePlan (InitialClear Unseen LocalPeers members)

variable (d : Target.Selectors m q)

variable (w : Nat)

def renewed : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → ¬ Unseen i t →
    Renewal.Covered i t ∧ LocalPeers i t ∧ (members i t).card ≤ w+1

def bright : PublicEvent m := fun z k t ↦
  renewed d w z k t ∧ ¬ cold d z k t

def mutualPairs : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → ¬ Unseen i t →
    Mutual i t ∧ Subview.PairBatches i t ∧ (members i t).card ≤ w+1

def mutualDuo : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → ¬ Unseen i t → Mutual i t

theorem renew_pairs : RealSub q (mutualPairs d w) (renewed d w) := by
  intro z k _ _ t run just hit seen
  obtain ⟨shared,pairs,size⟩ := just hit seen
  exact ⟨shared.covered run hit,Subview.pair_batches run hit.2.2 pairs,size⟩

theorem renew_two (few : ∀ z, m z ≤ 1) : RealSub q (mutualDuo d) (renewed d 1) := by
  intro z k _ _ t run just hit seen
  exact ⟨(just hit seen).covered run hit,(run.duo_sees (few z) hit.2.2).localPeers,
    (TracePlan.members_le _ _).trans (Nat.succ_le_succ (few z))⟩

theorem renewal_paid : RealSub q (bright d w) (safe d (seats q w)) := by
  intro z k pos _ t run yes hit
  have seen : ¬ Unseen (d z).2.2.1 t := fun dark ↦ yes.2 ⟨hit,dark⟩
  obtain ⟨covered,peers,few⟩ := yes.1 hit seen
  exact (Cuts.local_light run hit peers few).mpr ((clear_iff run pos hit covered).mpr seen)

theorem between_renewed :
    BetweenEvents q (cold d) (rest d (seats q w)) (exceptFor (renewed d w)) := by
  intro z k pos le t run
  refine ⟨cold_rest d _ z k pos le t run,?_⟩
  rintro ⟨hit,unpaid⟩
  exact or_iff_not_imp_left.mpr fun seen yes ↦
    unpaid (renewal_paid d w z k pos le t run ⟨yes,seen⟩ hit)

theorem between_duo_renewed (few : ∀ z, m z ≤ 1) :
    BetweenEvents q (cold d) (rest d (fun z ↦ q z+1)) (exceptFor (mutualDuo d)) := by
  intro z k pos le t run
  refine ⟨cold_rest d _ z k pos le t run,?_⟩
  rintro ⟨hit,unpaid⟩
  refine or_iff_not_imp_left.mpr fun seen yes ↦ unpaid ?_
  have covered := (yes hit (fun dark ↦ seen ⟨hit,dark⟩)).covered run hit
  exact (Cuts.duo_light run (few z) hit).mpr ((clear_iff run pos hit covered).mpr
    (fun dark ↦ seen ⟨hit,dark⟩))

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
