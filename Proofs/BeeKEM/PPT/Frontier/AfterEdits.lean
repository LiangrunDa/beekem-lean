module

public import Proofs.BeeKEM.PPT.Frontier.AfterDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {M Q h k : Nat} {i : Wide.Slot Q} {t : Transcript (User M)} {hh : 0 < h}

noncomputable def edits (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :=
  min (Cuts.initial hh i t).card (rest k t).card +
    min (Cuts.old hh i t).card (Cuts.held k i t).card

private theorem rest_le (k : Nat) (t : Transcript (User M)) :
    (rest k t).card ≤ (LeafChoice.blocked k t).card :=
  Finset.card_filter_le _ _

theorem edits_bound (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Cuts.Full hh k i t) : price hh k i t ≤ (Q+1)^edits hh k i t := by
  have many := (Cuts.total_le run hit ok).trans (Density.touched_bound run hit)
  unfold Cuts.total at many
  have fewer := rest_le k t
  have sep {a b : Nat} (small : a+b ≤ Q+1) : (a+b).choose a ≤ (Q+1)^min a b := by
    rcases le_total a b with le | le
    · rw [min_eq_left le]
      exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left small _)
    rw [min_eq_right le,Nat.choose_symm_add]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left small _)
  rw [edits,pow_add,price,Cuts.rowCost,Separator.fee,Separator.fee]
  exact Nat.mul_le_mul (sep (by omega)) (sep (by omega))

theorem not_more (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :
    price hh k i t ≤ Cuts.price hh k i t := by
  rw [price,Cuts.price,Cuts.firstCost,Separator.fee,Separator.fee]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.add_le_add_left (rest_le k t) _))

theorem edits_le (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :
    edits hh k i t ≤ (rest k t).card + (Cuts.held k i t).card :=
  Nat.add_le_add (min_le_right _ _) (min_le_right _ _)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
