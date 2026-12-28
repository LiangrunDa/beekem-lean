module

public import Proofs.BeeKEM.Security.LinearPoolWideLayer
public import Proofs.BeeKEM.Security.WideTerminal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Meter

open Cost (Tick)
open Batch.Path

variable {P : Suite} {m q h : Nat} (fill : P.SK) (i : Slot q)
    (pool : Index m q h → P.PK) (side : Draw P m q h) (vs : Fin h → Version P)

def register : Tick (Table P m q h) :=
  let tab := Cost.Path.table fun j : Index m q h ↦
    (⟨rebuild i side pool vs ((code m q h).symm j), 8⟩ : Tick P.PK)
  ⟨fun a ↦ tab.value (code m q h a), tab.steps + 1⟩

theorem register_value : (register i pool side vs).value = rebuild i side pool vs := by
  simp [register, Cost.Path.table_value]

theorem register_steps : (register i pool side vs).steps ≤ count m q h * 11 + 3 :=
  Nat.add_le_add_right (Cost.Path.table_steps (p := 8) (fun _ ↦ le_refl _)) 1

variable (tab : Table P m q h) (s : Slot q) (cut : Nat)

def send (l : Fin h) : Tick (Version P) :=
  let xs := Batch.Pool.place fill (allKeys tab) (cells tab side s)
  let pk := parent (root side s) xs l
  let built := if l.val < cut then Cost.Path.build (xs l) pk.1 fill false
    else Cost.Path.build (xs l) pk.1 pk.2 true
  ⟨built.value, built.steps + 8⟩

theorem send_value (l : Fin h) :
    (send fill side tab s cut l).value =
      emit fill (root side s) (allKeys tab) (cells tab side s) cut l := by
  simp only [send, emit, frames]
  split <;> exact Cost.Path.build_value _ _ _ _

theorem send_steps (l : Fin h) :
    (send fill side tab s cut l).steps ≤ count m q h * 10 + 11 := by
  apply Nat.add_le_add_right _ 8
  split <;> exact Cost.Path.build_steps _ _ _ _ (le_refl _)

variable (last : Bool)

def cacheRow (s : Slot q) : Tick (Fin h → Version P) :=
  if s = i then ⟨vs, 2⟩ else
    let c := if last then h else if s < i then h else 0
    let z := Cost.Path.table (send fill side tab s c)
    ⟨z.value, z.steps + 4⟩

theorem cacheRow_value (s : Slot q) :
    (cacheRow fill i side vs tab last s).value =
      if s = i then vs
      else emit fill (root side s) (allKeys tab) (cells tab side s)
        (if last then h else if s < i then h else 0) := by
  simp only [cacheRow]
  split
  · rfl
  · simp only [Cost.Path.table_value, send_value]

theorem cacheRow_steps (s : Slot q) :
    (cacheRow fill i side vs tab last s).steps ≤ Cost.Path.arrayBound h (count m q h) + 4 := by
  rw [cacheRow]
  split
  · change 2 ≤ _
    omega
  · exact Nat.add_le_add_right (Cost.Path.table_steps
      (send_steps fill side tab s _)) 4

structure Cache (P : Suite) (m q h : Nat) where
  book : Table P m q h
  rows : Slot q → Fin h → Version P

def Cache.inputs (C : Cache P m q h) (hh : 0 < h) := machine hh C.book C.rows

def draws (q h N : Nat) := N + (q+1) * (1 + 2*h*N) + (q+1) + 1

def prepare : Tick (Cache P m q h) :=
  let table := register i pool side vs
  let rows := Cost.Path.table (cacheRow fill i side vs table.value last)
  ⟨⟨table.value, rows.value⟩, table.steps + rows.steps + 3 * draws q h (count m q h) + 4⟩

theorem prepare_row (hh : 0 < h) :
    (prepare fill i pool side vs false).value.inputs hh = render hh fill i pool side vs := by
  simp only [prepare, Cache.inputs, register_value, Cost.Path.table_value, cacheRow_value,
    Bool.false_eq_true, ↓reduceIte, render, rest]

theorem prepare_root (hh : 0 < h) :
    (prepare fill i pool side vs true).value.inputs hh = terminalMachine hh fill i pool side vs := by
  simp only [prepare, Cache.inputs, register_value, Cost.Path.table_value, cacheRow_value,
    ↓reduceIte, terminalMachine]

def prepareBound (q h N : Nat) := N * 11 + 3 +
    ((q+1) * (Cost.Path.arrayBound h N + 4 + 3) + 2) + 3 * draws q h N + 4

theorem prepare_steps :
    (prepare fill i pool side vs last).steps ≤ prepareBound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (register_steps i pool side vs)
    (Cost.Path.table_steps (cacheRow_steps fill i side vs _ last))) _) 4

theorem prepare_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ prepareBound (q z) (h z) (N z)) :=
  let s := pq.add (PolyBound.const 1)
  let row := (PolyBound.const 1).add (((PolyBound.const 2).mul ph).mul pn)
  let d := (((pn.add (s.mul row)).add s).add (PolyBound.const 1))
  let t := ((pn.mul (PolyBound.const 11)).add (PolyBound.const 3))
  let cell := ((Cost.Path.array_poly ph pn).add (PolyBound.const 4)).add (PolyBound.const 3)
  ((t.add ((s.mul cell).add (PolyBound.const 2))).add ((PolyBound.const 3).mul d)).add
    (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Meter
