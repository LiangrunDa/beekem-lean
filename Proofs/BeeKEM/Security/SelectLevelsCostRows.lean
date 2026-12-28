module

public import Proofs.BeeKEM.Security.SelectLevelsCostLayer
public import Proofs.BeeKEM.Security.LinearPoolWideRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Wide.Meter (Cache send send_value send_steps)

variable {P : Suite} {m q h : Nat} (M : Profile m q) (hh : 0 < h) (fill : P.SK)
    (j : Slot q) (pool : Index m q h → P.PK) (x : Draw P m q h) (vs : Fin h → Version P)

def publicInputs (C : Cache P m q h) := machine M hh C.book x C.rows

def register : Tick (Table P m q h) :=
  let tab := Cost.Path.table fun a : Index m q h ↦
    (⟨rebuild M j x pool vs ((code m q h).symm a), 16⟩ : Tick P.PK)
  ⟨fun a ↦ tab.value (code m q h a), tab.steps + 1⟩

theorem register_value : (register M j pool x vs).value = rebuild M j x pool vs := by
  simp [register, table_value]

theorem register_steps : (register M j pool x vs).steps ≤ count m q h * 19 + 3 :=
  Nat.add_le_add_right (table_steps (p := 16) (fun _ ↦ le_refl _)) 1

def cacheCell (tab : Table P m q h) (s : Slot q) (l : Fin h) : Tick (Version P) :=
  if s = j ∧ l.val < M.keep j then ⟨vs l, 6⟩ else
    let c := if s.val < j.val then min h (M.keep s) else 0
    let z := send fill x tab s c l
    ⟨z.value, z.steps + 8⟩

theorem cacheCell_value (tab : Table P m q h) (s : Slot q) (l : Fin h) :
    (cacheCell M fill j x vs tab s l).value = if s = j ∧ l.val < M.keep j then vs l
      else rest M fill j.val tab x s l := by
  simp only [cacheCell]
  split
  · rfl
  · exact send_value fill x tab s _ l

theorem cacheCell_steps (tab : Table P m q h) (s : Slot q) (l : Fin h) :
    (cacheCell M fill j x vs tab s l).steps ≤ count m q h * 10 + 19 := by
  rw [cacheCell]
  split
  · change 6 ≤ _
    omega
  · exact Nat.add_le_add_right (send_steps fill x tab s _ l) 8

def rowBound (h N : Nat) := h * (N * 10 + 19 + 3) + 2

def cacheRow (tab : Table P m q h) (s : Slot q) : Tick (Fin h → Version P) :=
  Cost.Path.table (cacheCell M fill j x vs tab s)

theorem cacheRow_steps (tab : Table P m q h) (s : Slot q) :
    (cacheRow M fill j x vs tab s).steps ≤ rowBound h (count m q h) + 8 :=
  (table_steps (cacheCell_steps M fill j x vs tab s)).trans (Nat.le_add_right _ _)

def prepare : Tick (Cache P m q h) :=
  let tab := register M j pool x vs
  let rows := Cost.Path.table (cacheRow M fill j x vs tab.value)
  ⟨⟨tab.value, rows.value⟩, tab.steps + rows.steps + 3 * Wide.Meter.draws q h (count m q h) + 4⟩

theorem prepare_book : (prepare M fill j pool x vs).value.book = rebuild M j x pool vs :=
  register_value M j pool x vs

theorem prepare_value :
    publicInputs M hh x (prepare M fill j pool x vs).value = render M hh fill j pool x vs := by
  simp only [prepare, publicInputs, register_value, table_value, cacheRow, cacheCell_value, render]

def prepareBound (q h N : Nat) := N * 19 + 3 +
    ((q+1) * (rowBound h N + 8 + 3) + 2) + 3 * Wide.Meter.draws q h N + 4

theorem prepare_steps :
    (prepare M fill j pool x vs).steps ≤ prepareBound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (register_steps M j pool x vs)
    (table_steps (cacheRow_steps M fill j x vs _))) _) 4

variable (start : Nat)

def stageRow (s : Slot q) : Tick (Fin h → Version P) :=
  let c := if s.val < start then min h (M.keep s) else 0
  let z := Cost.Path.table (send fill x (table x) s c)
  ⟨z.value, z.steps + 6⟩

theorem stageRow_value (s : Slot q) :
    (stageRow M fill x start s).value = rest M fill start (table x) x s := by
  simp only [stageRow, table_value, send_value, rest]

theorem stageRow_steps (s : Slot q) :
    (stageRow M fill x start s).steps ≤ rowBound h (count m q h) + 8 :=
  Nat.add_le_add (table_steps (p := count m q h * 10 + 19) fun l ↦
    (send_steps fill x (table x) s _ l).trans (Nat.add_le_add_left (by decide : 11 ≤ 19) _))
    (by decide : 6 ≤ 8)

def fromSide : Tick (Cache P m q h) :=
  let rows := Cost.Path.table (stageRow M fill x start)
  ⟨⟨table x, rows.value⟩, rows.steps + 3 * Wide.Meter.draws q h (count m q h) + 4⟩

theorem fromSide_book : (fromSide M fill x start).value.book = table x := rfl

theorem fromSide_value :
    publicInputs M hh x (fromSide M fill x start).value = stage M hh fill x start := by
  simp only [fromSide, publicInputs, table_value, stageRow_value, stage]

theorem fromSide_steps :
    (fromSide M fill x start).steps ≤ prepareBound q h (count m q h) := by
  have small := table_steps (stageRow_steps M fill x start)
  exact Nat.add_le_add_right (Nat.add_le_add_right (small.trans (Nat.le_add_left _ _)) _) _

theorem prepare_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ prepareBound (q z) (h z) (N z)) :=
  let s := pq.add (PolyBound.const 1)
  let row := (PolyBound.const 1).add (((PolyBound.const 2).mul ph).mul pn)
  let d := (((pn.add (s.mul row)).add s).add (PolyBound.const 1))
  let t := ((pn.mul (PolyBound.const 19)).add (PolyBound.const 3))
  let price := (((pn.mul (PolyBound.const 10)).add (PolyBound.const 19)).add (PolyBound.const 3))
  let rowPrice := (ph.mul price).add (PolyBound.const 2)
  let cell := (rowPrice.add (PolyBound.const 8)).add (PolyBound.const 3)
  ((t.add ((s.mul cell).add (PolyBound.const 2))).add ((PolyBound.const 3).mul d)).add
    (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
