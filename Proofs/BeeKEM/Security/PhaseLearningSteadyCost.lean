module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyWords
public import Proofs.BeeKEM.Security.CommonPackLabelMeter
public import Proofs.BeeKEM.Security.SelectCostLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)
open Pack.Labeling.Cache (pairing pairing_iff pairing_steps query query_iff pairPrice pairPrice_poly)
open Cost (Tick scanBound scan_poly)
open Cost.Path (gather gather_value gather_steps)

namespace Journal.Words

variable {m q W : Nat} (D : Words m q W)

def compact (xs : List (Query (User m))) : Tick (List (Query (User m))) :=
  Cost.collect (fun r ↦ ⟨Option.guard (keep ·) r,6⟩) xs

theorem compact_value (xs : List (Query (User m))) : (compact xs).value = key xs := by
  rw [compact,Cost.collect_value,key,← List.filterMap_eq_filter]

def probe (s : Wide.Slot q) (xs : List (Query (User m))) (i : Fin W) : Tick Bool :=
  let cost := pairing query xs (D.entry s i)
  ⟨cost.value,cost.steps+4⟩

theorem probe_value (s : Wide.Slot q) (xs : List (Query (User m))) (i : Fin W) :
    (D.probe s xs i).value = Pack.Labeling.sameLog xs (D.entry s i) :=
  Bool.eq_iff_iff.mpr ((pairing_iff query_iff ..).trans (Pack.Labeling.sameLog_iff ..).symm)

theorem probe_steps (s : Wide.Slot q) (xs : List (Query (User m))) (i : Fin W)
    (len : xs.length ≤ q+1) :
    (D.probe s (key xs) i).steps ≤ pairPrice (q+1) 12 + 4 := by
  refine Nat.add_le_add_right (pairing_steps _
    ((List.length_filter_le keep xs).trans len) ?_) 4
  intro r hit y
  have yes := (List.mem_filter.mp hit).2
  cases r <;> cases y <;> first | exact le_rfl | contradiction

def run (s : Wide.Slot q) (xs : List (Query (User m))) : Tick (Fin (W+1)) :=
  let input := compact xs
  let slots := gather fun i : Fin W ↦ ⟨i,1⟩
  let found := Select.Meter.first (D.probe s input.value) slots.value
  ⟨tag found.value,input.steps+slots.steps+found.steps+4⟩

theorem run_value (s : Wide.Slot q) (xs : List (Query (User m))) :
    (D.run s xs).value = D.field.get s xs := by
  simp only [run,compact_value,gather_value,Select.Meter.first_value,D.probe_value]
  rfl

def program : Feature.Program D.field := ⟨D.run,D.run_value⟩

def charge (q W : Nat) :=
  scanBound (q+1) 6 + (W*4+1) + scanBound W (pairPrice (q+1) 12+4) + 4

theorem within : D.program.Within (charge q W) := by
  intro s xs len _
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Cost.collect_steps (f := fun r ↦ ⟨Option.guard (keep ·) r,6⟩) len (fun _ _ ↦ le_rfl))
    (gather_steps (f := fun i : Fin W ↦ ⟨i,1⟩) (p := 1) (fun _ ↦ le_rfl))) ?_) 4
  refine Select.Meter.first_steps (by rw [gather_value,List.length_ofFn]) ?_
  intro i _
  rw [compact_value]
  exact D.probe_steps _ _ _ len

theorem charge_poly {q W : Nat → Nat} (pq : PolyBound q) (pw : PolyBound W) :
    PolyBound (fun z ↦ charge (q z) (W z)) :=
  let len := pq.add (PolyBound.const 1)
  let four := PolyBound.const 4
  let cost := (pairPrice_poly len (PolyBound.const 12)).add four
  let slots := (pw.mul four).add (PolyBound.const 1)
  (((scan_poly len (PolyBound.const 6)).add slots).add (scan_poly pw cost)).add four

def space := ∑ s : Wide.Slot q, ∑ i : Fin W, ((D.entry s i).length + 1)

theorem size (f : Wide.Slot q → Fin W → Transcript (User m))
    (len : ∀ s i, (f s i).log.length ≤ q+1) :
    (make f).space ≤ (q+1)*(W*(q+2)) := by
  calc
    _ ≤ ∑ _s : Wide.Slot q, ∑ _i : Fin W, (q+2) := by
      refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      rw [made]
      exact Nat.succ_le_succ ((List.length_filter_le ..).trans
        ((Pack.through_length ..).trans (len s i)))
    _ = _ := by simp [Wide.Slot]

end Journal.Words

end Proofs.BeeKEM.Security.Live.Phase.Learning
