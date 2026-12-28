module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveSheet
import Batteries.Data.Vector.Lemmas

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open Cost (Tick)
open Select.Meter.Log (fillBound fill_poly)

variable {α : Type} {r m q L p : Nat}

def pack (f : Fin r → Tick α) : Tick (Vector α r) :=
  let a := Cost.Path.table f
  ⟨Vector.ofFn a.value,a.steps + 2*r + 1⟩

def rowCost (r p : Nat) := fillBound r p + 2*r + 1

theorem pack_get (f : Fin r → Tick α) (i : Fin r) :
    (pack f).value.get i = (f i).value := by
  simp only [pack,Cost.Path.table_value,Vector.get_ofFn]

theorem pack_steps {f : Fin r → Tick α} (each : ∀ i, (f i).steps ≤ p) :
    (pack f).steps ≤ rowCost r p :=
  Nat.add_le_add_right (Nat.add_le_add_right (Cost.Path.table_steps each) _) _

theorem row_poly {r p : Nat → Nat} (pr : PolyBound r) (pp : PolyBound p) :
    PolyBound (fun z ↦ rowCost (r z) (p z)) :=
  ((fill_poly pr pp).add ((PolyBound.const 2).mul pr)).add (PolyBound.const 1)

structure Builder (m q L : Nat) where
  fallback : Tick (Fin L)
  initial : Fin L → User m → Tick Bool
  row : Fin L → Slot q → Tick Bool
  ask : User m → Fin (q+3) → Tick Bool

namespace Builder

variable (B : Builder m q L)

structure Within (p : Nat) : Prop where
  fallback : B.fallback.steps ≤ p
  initial : ∀ r a, (B.initial r a).steps ≤ p
  row : ∀ r j, (B.row r j).steps ≤ p
  ask : ∀ a c, (B.ask a c).steps ≤ p

def emit : Tick (Sheet m q L) :=
  let first := pack fun r ↦ pack (B.initial r)
  let rows := pack fun r ↦ pack (B.row r)
  let ask := pack fun a ↦ pack (B.ask a)
  ⟨⟨B.fallback.value,first.value,rows.value,ask.value⟩,
    B.fallback.steps + first.steps + rows.steps + ask.steps + 5⟩

def menu : Menu m q L where
  fallback := B.fallback.value
  mask r := ⟨fun a ↦ (B.initial r a).value, fun j ↦ (B.row r j).value⟩

def access : Access m := fun a c ↦ (B.ask a (index q c)).value

theorem emit_menu : B.emit.value.menu = B.menu := by
  unfold emit Sheet.menu menu
  simp only [pack, Cost.Path.table_value,Vector.get_ofFn]
  congr 1
  funext r
  exact congrArg₂ Mask.mk (funext fun _ ↦ Vector.get_ofFn ..)
    (funext fun _ ↦ Vector.get_ofFn ..)

theorem emit_access : B.emit.value.access = B.access := by
  funext a c
  simp only [Sheet.access,emit,pack_get,access]

theorem emit_design (k : Nat) :
    B.emit.value.design k = B.menu.design k B.access := by
  rw [design,emit_menu,emit_access]

def price (m q L p : Nat) :=
  p + rowCost L (rowCost (m+1) p) + rowCost L (rowCost (q+1) p) +
    rowCost (m+1) (rowCost (q+3) p) + 5

theorem emit_steps (each : B.Within p) :
    B.emit.steps ≤ price m q L p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add each.fallback
    (pack_steps (fun r ↦ pack_steps (each.initial r))))
    (pack_steps (fun r ↦ pack_steps (each.row r))))
    (pack_steps (fun a ↦ pack_steps (each.ask a)))) 5

theorem price_poly {m q L p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (L z) (p z)) :=
  let users := pm.add (PolyBound.const 1)
  let first := row_poly pl (row_poly users pp)
  let later := row_poly pl (row_poly (pq.add (PolyBound.const 1)) pp)
  let ask := row_poly users (row_poly (pq.add (PolyBound.const 3)) pp)
  (((pp.add first).add later).add ask).add (PolyBound.const 5)

end Builder

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
