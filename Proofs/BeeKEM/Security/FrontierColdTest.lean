module

public import Proofs.BeeKEM.Security.FrontierColdClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open Cost (Tick someOf someOf_true someOf_steps scan_poly)
open Wide.Select.Meter (first_value)
open Wide.Select.Meter.Log (records extract extract_value)

variable {m q : Nat → Nat}

namespace ColdClass

variable {M Q : Nat}

def detected (i : Slot Q) (t : Transcript (User M)) : Tick Bool :=
  let tab := extract t.log
  let found := Wide.Select.Meter.first (probe i t tab.value) tab.value.leaks
  ⟨found.value.isSome,tab.steps + found.steps + 1⟩

theorem detected_iff (i : Slot Q) (t : Transcript (User M)) :
    (detected i t).value = true ↔ TracePlan.Unseen i t := by
  simp only [detected,extract_value,first_value,List.find?_isSome,Prod.exists,
    probe_iff,Turns.visible,TracePlan.Unseen]
  simp only [records,Scan.mem_leaks]

theorem detected_steps (i : Slot Q) (t : Transcript (User M)) :
    (detected i t).steps ≤ (choose i t).steps :=
  Nat.add_le_add_left (by decide : 1 ≤ 4) _

end ColdClass

def coldTest (pq : PolyBound q) : Spot.Test m q where
  run z _ t := someOf (List.finRange (q z+1)) fun i ↦
    (Grow.marked i t).both (ColdClass.detected i t)
  cheap := by
    have size := pq.add (PolyBound.const 1)
    have scan := scan_poly size (PolyBound.const 4)
    have mark := (scan.add scan).add (PolyBound.const 1)
    have each := (mark.add (ColdClass.poly size pq)).add (PolyBound.const 1)
    refine ⟨_,scan_poly size each,?_⟩
    intro z k _ t len views
    apply someOf_steps List.length_finRange.le
    intro i _
    exact Nat.add_le_add_right (Nat.add_le_add (Online.Fold.mark_steps i t len)
      ((ColdClass.detected_steps i t).trans (ColdClass.steps len views i))) 1

theorem cold_scored (pq : PolyBound q) (z k : Nat) :
    EndFilter.scored ((coldTest (m := m) pq).run z k) k = cold m q z k := by
  funext t
  apply propext
  simp only [EndFilter.scored,coldTest,someOf_true,List.mem_finRange,true_and,Tick.both_true,
    Grow.marked_iff,ColdClass.detected_iff,cold,Many.someSlot,Screen.Accept]
  exact ⟨fun ⟨hit,i,mark,seen⟩ ↦ ⟨i,⟨hit,mark⟩,seen⟩,
    fun ⟨i,⟨hit,mark⟩,seen⟩ ↦ ⟨hit,i,mark,seen⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
