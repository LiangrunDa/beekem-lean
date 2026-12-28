module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPredictorBound
public import Proofs.BeeKEM.Security.SelectLevelsTurnsDemand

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

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

def count (t : Transcript (User m)) (j : Slot q) (b : User m) :=
  Timing.counter t.log ((t.dag.atEvent (j.val+1)).erase 0) b

theorem update (eq : Joint a t r) (pos : 0 < c) (le : c ≤ a) :
    Query.update b c ∈ t.log ↔ Query.update b c ∈ r.log := by
  rw [← Roster.update_log,← Roster.update_log]
  exact eq.part.mem pos le _

theorem same (eq : Joint (j.val+1) t r) (b : User m) :
    count t j b = count r j b := by
  have dag : t.dag.atEvent (j.val+1) = r.dag.atEvent (j.val+1) := by
    rw [DAG.atEvent,DAG.atEvent,eq.part.past _ le_rfl]
  unfold count Timing.counter
  congr 1
  ext u
  simp only [mem_filter,mem_erase,Scan.mem_updates,← dag]
  exact and_congr_right fun p ↦ update eq (Nat.pos_of_ne_zero p.1) (Cone.le_event p.2)

theorem bounded (t : Transcript (User m)) (j : Slot q) (b : User m) :
    count t j b ≤ q+1 := by
  refine (card_filter_le _ _).trans ?_
  have sub : (t.dag.atEvent (j.val+1)).erase 0 ⊆ Ioc 0 (q+1) := by
    intro u hu
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero ne,(Cone.le_event mem).trans j.isLt⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ioc,Nat.sub_zero])

theorem actual (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (j.val+1))
    (b : User m) : count t j b = atSlot t j b := by
  have pos := run.log.toActual.event (Nat.succ_pos _) up
  have no : 0 ∉ t.dag.atEvent (j.val+1) := fun mem ↦ lt_irrefl _ (pos.pos 0 mem)
  rw [count,erase_eq_of_notMem no,Turns.atSlot]

theorem target_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (b : User m) : atSlot t i b ≤ q+1 := by
  rw [← actual run hit.2.2]
  exact bounded t i b

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
