module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Policy

open TracePlan (mem_chosen)
open Common.Pack (Labeling)

variable {C : Policy m q} (r : Reader C)

theorem correct_of_covers (ok : Covers (C.atLog t) hh k i t) : C.misses hh k i t = 0 := by
  rw [misses_zero]
  constructor
  · rintro (b|j) mem
    · exact ok.2.1 b (mem_chosen.mp (mem_toLeft.mp (inl_mem_disjSum.mp mem)))
    exact ok.2.2 j (mem_chosen.mp (mem_toRight.mp (mem_erase.mp (inr_mem_disjSum.mp mem)).2))
  have safe := Labeling.wallet_iff_permitted.mp ok.1
  intro c mem
  rw [← Bool.not_eq_true]
  intro yes
  have accepted := safe c yes
  have no : Labeling.permitted k t c = false := by
    rcases c with b|j
    · exact (LeafChoice.mem_blocked (q := q) (h := h)).mp (inl_mem_disjSum.mp mem)
    have held : j ∈ Cuts.held k i t := inr_mem_disjSum.mp mem
    exact (Cuts.row_off (Replay.Nearby.before (mem_inter.mp (mem_toRight.mp held)).1)).mp held
  exact Bool.noConfusion (accepted.symm.trans no)

theorem unchanged (ok : Covers (C.atLog t) hh k i t) :
    (separate r).invert hh k i t = ∅ :=
  card_eq_zero.mp ((error_count hh k i t r).trans (correct_of_covers ok))

theorem normalized_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers (((separate r).policy i ∅).atLog t) hh k i t ↔ C.misses hh k i t = 0 := by
  rw [Encoder.covered_iff _ _ _ _ _ _ run hit,← error_count hh k i t r]
  simp only [subset_empty,disjoint_empty_left,and_true,card_eq_zero]

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
