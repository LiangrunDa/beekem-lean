module

public import Proofs.BeeKEM.PPT.Frontier.BeaconFees

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset

variable {M Q h k : Nat} {t : Transcript (User M)} {hh : 0 < h} {i : Wide.Slot Q}

private theorem users_le (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :
    (users Q k t).card ≤ price hh k i t := by
  let keys := RunBook.keys (Turns.want hh i t) (owed Q k t)
  have sub : users Q k t ⊆ keys.image Prod.fst := by
    intro x hx
    obtain ⟨l,job⟩ := (RunBook.jobs_ne (W := Turns.want hh i t x)).mpr (mem_filter.mp hx).2
    exact mem_image.mpr ⟨(x,l),RunBook.mem_keys.mpr job,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem price_extra (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    price hh k i t ≤ (users Q k t).card + (TracePlan.extra hh i t).toRight.card := by
  have sub : RunBook.keys (Turns.want hh i t) (owed Q k t) ⊆
      (users Q k t).image (fun x ↦ (x,0)) ∪
      (TracePlan.extra hh i t).toRight.image (RunBook.stamp t) := by
    rintro ⟨x,l⟩ mem
    have job := RunBook.mem_keys.mp mem
    rcases Nat.eq_zero_or_pos l with rfl | pos
    · have active : x ∈ users Q k t :=
        mem_filter.mpr ⟨mem_univ _,RunBook.jobs_ne.mp ⟨0,job⟩⟩
      exact mem_union_left _ (mem_image_of_mem _ active)
    exact mem_union_right _ (image_mono (RunBook.stamp t) (run.stale_extra hit.2.2)
      (RunBook.old_job run hit job pos))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem price_local (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (vis : TracePlan.LocalPeers i t) : price hh k i t = (users Q k t).card := by
  have no : (TracePlan.extra hh i t).toRight = ∅ := by
    ext j
    simp [run.local_extra hit.2.2 vis]
  have le := price_extra run hit
  rw [no,card_empty,Nat.add_zero] at le
  exact le_antisymm le (users_le hh k i t)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
