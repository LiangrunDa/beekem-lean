module

public import Proofs.BeeKEM.PPT.Frontier.AfterDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset

variable {M Q h k : Nat} {i : Wide.Slot Q} {t : Transcript (User M)} {hh : 0 < h}

open Classical in
noncomputable def unseen (t : Transcript (User M)) : Query (User M) → Bool
  | .compromise x s => decide (¬(s = ∅ ∧ Porch.Visited t x))
  | _ => false

noncomputable def further (t : Transcript (User M)) := t.log.countP (unseen t)

private def positions (Q k : Nat) (t : Transcript (User M)) :
    Query (User M) → Finset (Neighborhood.Coord M Q)
  | .compromise x s => Exposure.wallet Q k t x s
  | _ => ∅

theorem payment (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    (rest k t).card + (Cuts.held k i t).card ≤ k * further t := by
  classical
  let reads := (t.log.filter (unseen t)).toFinset
  let paid := reads.biUnion (positions Q k t)
  have pay {x : User M} {s : View} (leak : Query.compromise x s ∈ t.log)
      (keep : ¬(s = ∅ ∧ Porch.Visited t x)) : Exposure.wallet Q k t x s ⊆ paid := by
    intro c mem
    refine mem_biUnion.mpr ⟨Query.compromise x s, List.mem_toFinset.mpr ?_, mem⟩
    exact List.mem_filter.mpr ⟨leak, by simpa only [unseen, decide_eq_true_eq] using keep⟩
  have users : rest k t ⊆ paid.toLeft := by
    intro b mem
    obtain ⟨bad,fresh⟩ := mem_filter.mp mem
    rw [← Exposure.fee_left (i := i)] at bad
    obtain ⟨x,s,leak,old⟩ := Exposure.mem_revealed.mp (mem_inter.mp (mem_toLeft.mp bad)).2
    have eq := (Exposure.initial_mem.mp old).1
    exact mem_toLeft.mpr (pay leak (fun h ↦ (free_iff t b).mp fresh (eq ▸ h.2)) old)

  have rows : Cuts.held k i t ⊆ paid.toRight.erase i := by
    intro j mem
    have bad := (mem_inter.mp (mem_toRight.mp mem)).2
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro eq
      subst j
      exact Bool.noConfusion ((Cuts.target_permitted run hit).symm.trans
        (Exposure.revealed_iff.mp bad))
    obtain ⟨x,s,leak,old⟩ := Exposure.mem_revealed.mp bad
    have seen := (Exposure.row_mem.mp old).1
    exact mem_toRight.mpr (pay leak (fun h ↦ notMem_empty _ (h.1 ▸ seen)) old)
  calc
    _ ≤ paid.toLeft.card + paid.toRight.card :=
      Nat.add_le_add (card_le_card users) (card_le_card (rows.trans (erase_subset _ _)))
    _ = paid.card := card_toLeft_add_card_toRight
    _ ≤ reads.card * k := by
      refine card_biUnion_le_card_mul _ _ _ fun e _ ↦ ?_
      cases e <;> first | exact Exposure.wallet_bound run _ _ | exact Nat.zero_le _
    _ ≤ k * further t := by
      rw [Nat.mul_comm, further, List.countP_eq_length_filter]
      exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
