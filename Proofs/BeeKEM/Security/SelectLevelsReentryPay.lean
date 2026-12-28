module

public import Proofs.BeeKEM.Security.SelectLevelsReentryGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Reentry

open TracePlan (InitialClear Ordered roster members)
open LeafChoice (price blocked rotatedMembers others)
open Participation (authors)
open Replay (RealLog)

variable {hh : 0 < h} {i : Slot q} {k R : Nat} {t : Transcript (User m)}

def Affordable (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  (members i t).card ≤ R+1 ∨
    min (roster i t).toLeft.card (blocked k t).card +
      min (authors i t).card (rotatedMembers i t).card ≤ R+1 ∨
    2*(rotatedMembers i t).card + (others i t).card ≤ R+1 ∨
    cost hh k i t (roster i t) ≤ R

def Covered (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    InitialClear k i t ∧ Ordered i t ∧ Affordable hh k R i t

variable (run : RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem rows_le_authors :
    (roster i t).toRight.card ≤ (authors i t).card := by
  refine le_trans (card_le_card ?_) (Participation.recent_bound i t)
  exact fun _ mem ↦ mem_toRight.mpr (run.roster_recent hit.2.2 (mem_toRight.mp mem))

theorem authors_price (order : Ordered i t) :
    cost hh k i t (roster i t) + 1 ≤
      min (roster i t).toLeft.card (blocked k t).card +
        min (authors i t).card (rotatedMembers i t).card := by
  have self := LeafChoice.self_row hh i t
  rw [run.ordered_roster hit.2.2 order] at self
  have count := card_erase_add_one self
  have a := rows_le_authors run hit
  have b := LeafChoice.changed_bound i t
  unfold cost
  omega

theorem price_le (initial : InitialClear k i t) (order : Ordered i t)
    (paid : Affordable hh k R i t) : cost hh k i t (roster i t) ≤ R := by
  have full := (run.ordered_full hit order).mpr initial
  have eq := run.price_ordered hit.2.2 full order
  rcases paid with size | size | size | size
  · have le := LeafChoice.price_count hh full
    have count := run.ordered_count hit.2.2 order
    omega
  · have le := authors_price run hit order
    omega
  · have le := LeafChoice.price_rotations hh (run.ordered_roster hit.2.2 order) full
    omega
  exact size

omit hit in
theorem no_miss (paid : Covered hh k R i t) : ¬ LeafChoice.missed hh k R i t := by
  intro bad
  obtain ⟨initial,order,cheap⟩ := paid bad.1 bad.2.1
  obtain left | right := (missed_iff run).mp bad
  · exact left.2 initial
  exact ((ordered_remainder run order).mp right).2.2.2.not_ge
    (price_le run bad.1 initial order cheap)

end Reentry

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
