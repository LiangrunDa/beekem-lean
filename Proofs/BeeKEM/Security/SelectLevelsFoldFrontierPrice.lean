module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierConflict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset TracePlan Online
open Participation (blind mem_blind)

variable {m q h k : Nat} {p : 0 < h} {i : Slot q}
    {s : View} {t : Transcript (User m)} {M : Mask m q}

open Accounting

variable {P : Suite} {v : BeeKEM.Sample (User m) P} {d j l : Nat} {a b : User m}

variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
include run hit

theorem expensive (d₀ : 3 ≤ d) (yes : Cuts.Full p k i t)
    (high : (q+1)^d < Cuts.price p k i t) : extra d i t := by
  have needed : d < Cuts.edits p k i t :=
    lt_of_not_ge fun low ↦ high.not_ge ((Cuts.edits_bound run hit yes).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) low))
  have many := (Cuts.total_le run hit yes).trans (Density.touched_bound run hit)
  have before := (within_past run hit.2.2).trans (past_le run hit.2.2)
  have bound := requests run hit
  unfold Cuts.edits at needed
  unfold Cuts.total at many
  have low : 5 + t.log.countP readOnly ≤ q := by omega
  have late : 7 ≤ q := by omega
  by_cases vis : SeesPeers i t
  · have tall : d+1 < (members i t).card := lt_of_not_ge fun le ↦
      high.not_ge ((Cuts.peer_light run hit vis le).mpr ((run.peer_full hit vis).mp yes)).2
    have size := tall.trans_le ((card_le_card (run.members_people hit.2.2)).trans (people_adds i t))
    have inputs : adds i t ≤ (edits t).card := card_le_card (invites run hit.2.2)
    exact ⟨by omega,low,late,.inr (.inr tall)⟩
  exact ⟨missed_changes run hit.2.2 vis,low,late,.inl vis⟩

theorem cold_denied (pos : 0 < k) (dark : Unseen i t) : ¬ Cuts.Full p k i t :=
  fun full ↦ no_roster_cover run hit dark pos ((exists_cover p (run.ready hit)).mpr full)

theorem two_changes (pos : 0 < k) (few : (edits t).card ≤ 2) :
    (Cuts.Full p k i t ∧ Cuts.price p k i t ≤ (q+1)^3) ↔ ¬ Unseen i t := by
  refine ⟨fun ok dark ↦ cold_denied run hit pos dark ok.1,fun clear ↦ ?_⟩
  have good : Cuts.Full p k i t := by
    by_contra fail
    exact (Nat.not_succ_le_self 2) ((denied (d := 3) run hit pos fail clear).1.trans few)
  exact ⟨good,le_of_not_gt fun large ↦ (Nat.not_succ_le_self 2)
    ((expensive run hit le_rfl good large).1.trans few)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
