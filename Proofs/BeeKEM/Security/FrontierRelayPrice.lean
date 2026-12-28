module

public import Proofs.BeeKEM.Security.FrontierRelayTrace
public import Proofs.BeeKEM.Security.FrontierRelayRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan

variable {m q h k d : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}
variable (run : Replay.RealLog q p k t)
include run

theorem relay_rows :
    ∃ R : View, R.card ≤ t.log.countP delivery ∧
      ∀ i : Slot q, IsUpdate t.log (i.val+1) → ∀ j ∈ Cuts.old p i t, j.val+1 ∈ R := by
  obtain ⟨_,_,R,log,few,ok⟩ := Relay.history run
  exact ⟨R,few,fun _ up ↦ Relay.old_subset run up log ok⟩

theorem old_traffic (up : IsUpdate t.log (i.val+1)) :
    (Cuts.old p i t).card ≤ t.log.countP delivery := by
  obtain ⟨R,few,all⟩ := relay_rows run
  apply le_trans _ few
  exact card_le_card_of_injOn (fun j : Slot q ↦ j.val+1)
    (fun j hj ↦ all i up j hj) (fun _ _ _ _ eq ↦ Fin.ext (Nat.succ.inj eq))

theorem edits_traffic (up : IsUpdate t.log (i.val+1)) :
    Cuts.edits p k i t ≤ (audience t ∪ emptyReads t).card + 1 + t.log.countP delivery := by
  have first := blocked_le run
  have second := old_traffic run up
  unfold Cuts.edits
  omega

theorem edits_visible (up : IsUpdate t.log (i.val+1)) (vis : Visible t) :
    Cuts.edits p k i t ≤ 2 * t.log.countP delivery + 1 := by
  have few := edits_traffic run up
  rw [no_empty vis,union_empty] at few
  have cost := count_audience t
  omega

theorem price_visible (hit : Screen.Accept k i.val t) (full : Cuts.Full p k i t)
    (vis : Visible t) (few : 2 * t.log.countP delivery + 1 ≤ d) :
    Cuts.price p k i t ≤ (q+1)^d :=
  (Cuts.edits_bound run hit full).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((edits_visible run hit.2.2 vis).trans few))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
