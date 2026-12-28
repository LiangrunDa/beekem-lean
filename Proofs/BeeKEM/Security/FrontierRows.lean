module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}
    (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
include run hit

theorem roster_rows (S : Finset (User m))
    (authors : ∀ a j, 0 < j → j ∈ t.dag.atEvent (i.val+1) → Query.update a j ∈ t.log → a ∈ S) :
    (roster i t).toRight.card ≤ S.card := by
  have sub : (roster i t).toRight ⊆ (S.image (lastCoord i t)).toRight := by
    intro j mem
    obtain ⟨⟨a,up⟩,latest⟩ := row_recent.mp (run.roster_recent hit.2.2 (mem_toRight.mp mem))
    have last := latest a up
    exact mem_toRight.mpr (mem_image.mpr
      ⟨a,authors a _ (Nat.succ_pos _) last.1 up,last_row up last⟩)
  exact (card_le_card sub).trans (card_toRight_le.trans card_image_le)

theorem rows_by_authors_local (vis : LocalPeers i t) (S : Finset (User m))
    (authors : ∀ a j, 0 < j → Query.update a j ∈ t.log → a ∈ S) :
    (Cuts.old p i t).card + 1 ≤ S.card := by
  rw [Cuts.old,card_erase_add_one (LeafChoice.self_row p i t),run.local_roster hit.2.2 vis]
  exact roster_rows run hit S (fun a j pos _ ↦ authors a j pos)

theorem rows_by_authors (vis : SeesPeers i t) (S : Finset (User m))
    (authors : ∀ a j, 0 < j → Query.update a j ∈ t.log → a ∈ S) :
    (Cuts.old p i t).card + 1 ≤ S.card :=
  rows_by_authors_local run hit vis.localPeers S authors

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
