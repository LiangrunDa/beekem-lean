module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoHit
public import Proofs.BeeKEM.Security.SelectLevelsFoldLog
public import Proofs.BeeKEM.Security.SelectLevelsReentryEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan (chosen required roster)
open Online

namespace Online.Cuts

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}

theorem coords_card :
    (initial hh i t).card + (old hh i t).card + 1 = (chosen (required hh i t)).card := by
  rw [initial,old,Nat.add_assoc,card_erase_add_one (LeafChoice.self_row hh i t),
    card_toLeft_add_card_toRight]

theorem roster_coords (same : chosen (required hh i t) = roster i t) :
    (initial hh i t).card + (old hh i t).card + 1 ≤ (TracePlan.members i t).card := by
  rw [coords_card,same]
  exact card_image_le

theorem peer_coords (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (vis : TracePlan.SeesPeers i t) :
    (initial hh i t).card + (old hh i t).card + 1 ≤ (TracePlan.members i t).card :=
  roster_coords (run.peer_roster up vis)

theorem pair_coords (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (few : (TracePlan.people i t).card ≤ 2) :
    (initial hh i t).card + (old hh i t).card ≤ 1 :=
  Nat.le_of_succ_le_succ ((peer_coords run up (run.sees_pair up few)).trans
    ((card_le_card (run.members_people up)).trans few))

theorem duo_coords (run : Replay.RealLog q hh k t) (few : m ≤ 1)
    (up : IsUpdate t.log (i.val+1)) :
    (initial hh i t).card + (old hh i t).card ≤ m :=
  Nat.le_of_succ_le_succ ((roster_coords (run.duo_roster few up)).trans (TracePlan.members_le i t))

theorem price_single (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) (one : (initial hh i t).card + (old hh i t).card ≤ 1) :
    price hh k i t ≤ max 1 (q-1) := by
  have many := (total_le run hit full).trans (Density.touched_bound run hit)
  unfold total at many
  unfold price firstCost rowCost Separator.fee
  generalize (initial hh i t).card = a at *
  generalize (old hh i t).card = b at *
  have ab : a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Nat.choose_zero_right,
    Nat.choose_one_right,one_mul,mul_one] <;> omega

theorem candidates_light (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (checked : TracePlan.CandidatesClear k i t) {r : Nat}
    (size : (TracePlan.members i t).card + (TracePlan.candidates i t).card ≤ r+1) :
    (Full hh k i t ∧ price hh k i t ≤ (q+1)^r) ↔ TracePlan.InitialClear k i t := by
  have le : (initial hh i t).card + (old hh i t).card ≤ r :=
    Nat.le_of_succ_le_succ (coords_card.trans_le ((run.card_candidates hit.2.2).trans size))
  have small : edits hh k i t ≤ r :=
    (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans le
  rw [← run.clear_full hit checked]
  exact ⟨And.left,fun ok ↦ ⟨ok,(edits_bound run hit ok).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) small)⟩⟩

theorem local_light (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : TracePlan.LocalPeers i t) {r : Nat} (size : (TracePlan.members i t).card ≤ r+1) :
    (Full hh k i t ∧ price hh k i t ≤ (q+1)^r) ↔ TracePlan.InitialClear k i t :=
  candidates_light run hit (vis.clear k) (by rwa [vis.empty,card_empty,add_zero])

theorem peer_light (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : TracePlan.SeesPeers i t) {r : Nat} (size : (TracePlan.members i t).card ≤ r+1) :
    (Full hh k i t ∧ price hh k i t ≤ (q+1)^r) ↔ TracePlan.InitialClear k i t :=
  local_light run hit vis.localPeers size

theorem pair_light (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (few : (TracePlan.people i t).card ≤ 2) :
    (Full hh k i t ∧ price hh k i t ≤ max 1 (q-1)) ↔ TracePlan.InitialClear k i t := by
  rw [← run.peer_full hit (run.sees_pair hit.2.2 few)]
  exact ⟨And.left,fun ok ↦ ⟨ok,price_single run hit ok (pair_coords run hit.2.2 few)⟩⟩

theorem duo_light (run : Replay.RealLog q hh k t) (few : m ≤ 1)
    (hit : Screen.Accept k i.val t) :
    (Full hh k i t ∧ price hh k i t ≤ q+1) ↔ TracePlan.InitialClear k i t := by
  rw [← run.duo_full few hit]
  exact ⟨And.left,fun ok ↦ ⟨ok,(price_single run hit ok
    ((duo_coords run few hit.2.2).trans few)).trans (by omega)⟩⟩

end Online.Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
