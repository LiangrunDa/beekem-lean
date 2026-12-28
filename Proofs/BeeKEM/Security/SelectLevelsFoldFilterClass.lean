module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterFound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

def classify (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Fin 4) :=
  let x := scan k i t 0
  let y := scan k i t 1
  let z := scan k i t 2
  ⟨if x.value then 0 else if y.value then 1 else if z.value then 2 else 3,
    x.steps + y.steps + z.steps + 4⟩

def codeFee (q : Nat) :=
  let u := bound (q+1) q
  u + u + u + 4

theorem classify_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1))
    (k : Nat) (i : Slot q) : (classify k i t).steps ≤ codeFee q :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (scan_steps len views k i 0)
    (scan_steps len views k i 1)) (scan_steps len views k i 2)) 4

theorem code_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ codeFee (q z)) :=
  let u := poly (pq.add (PolyBound.const 1)) pq
  ((u.add u).add u).add (PolyBound.const 4)

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) (pos : 0 < k)
include run hit pos

theorem first_iff : (classify k i t).value = 0 ↔ Unseen i t := by
  simp only [← dark (k := k),← scan_iff run hit pos,classify]
  split_ifs <;> simp_all

theorem second_iff : (classify k i t).value = 1 ↔ ¬ Unseen i t ∧ Found k i t 1 := by
  simp only [← dark (k := k),← scan_iff run hit pos,classify]
  split_ifs <;> simp_all

theorem third_iff : (classify k i t).value = 2 ↔
    ¬ Unseen i t ∧ ¬ Found k i t 1 ∧ Found k i t 2 := by
  simp only [← dark (k := k),← scan_iff run hit pos,classify]
  split_ifs <;> simp_all

theorem last_iff : (classify k i t).value = 3 ↔ InitialClear k i t := by
  rw [← not_iff_not,← all_iff run hit pos]
  simp only [← scan_iff run hit pos,classify]
  split_ifs <;> simp_all

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
