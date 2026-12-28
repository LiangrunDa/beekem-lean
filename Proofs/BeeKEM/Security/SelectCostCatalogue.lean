module

public import Proofs.BeeKEM.Security.SelectCostLeast
public import Proofs.BeeKEM.Security.PastLogFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick)
open Cost.Path (table_value table_steps)
open PastLog (Catalogue Histories)

variable {m q L N : Nat} (C : Catalogue m q L)

def cache : Tick (Slot q → Fin L → Mask m q) :=
  Cost.Path.table fun i ↦ Cost.Path.table fun r ↦
    let t := C.past i r
    leastMask t.dag t.log i

theorem cache_value : (cache C).value = C.menu.mask := by
  simp only [cache, table_value, leastMask_value]
  rfl

def cachedMenu : Tick (Menu m q L) :=
  let buf := cache C
  let active : ∀ i r, (buf.value i r).row i = true := by
    rw [show buf.value = C.menu.mask from cache_value C]
    exact C.menu.active
  ⟨⟨buf.value, active, C.fallback⟩, buf.steps + 2⟩

theorem cachedMenu_value : (cachedMenu C).value = C.menu := by
  apply Menu.mk.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨cache_value C, rfl⟩

def cacheBound (m q L N : Nat) :=
  fillBound (q+1) (fillBound L (leastBound m q N)) + 2

theorem cachedMenu_steps (limit : ∀ i r, (C.past i r).log.length ≤ N) :
    (cachedMenu C).steps ≤ cacheBound m q L N := by
  apply Nat.add_le_add_right _ 2
  apply table_steps
  intro i
  apply table_steps
  intro r
  exact leastMask_steps i _ _ (limit i r)

section Family

variable {m q L N : Nat → Nat}

theorem cache_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (pn : PolyBound N) :
    PolyBound (fun z ↦ cacheBound (m z) (q z) (L z) (N z)) :=
  (fill_poly (pq.add (PolyBound.const 1)) (fill_poly pl (least_poly pm pq pn))).add
    (PolyBound.const 2)

theorem catalogue_cost (H : Histories m q L)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (pn : PolyBound N)
    (limit : ∀ z k, 1 ≤ k → ∀ i r, ((H z k).past i r).log.length ≤ N z) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k →
      (cachedMenu (H z k)).value = PastLog.menus H z k ∧ (cachedMenu (H z k)).steps ≤ p z :=
  ⟨_, cache_poly pm pq pl pn, fun z k pos ↦
    ⟨cachedMenu_value _, cachedMenu_steps _ (limit z k pos)⟩⟩

end Family

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
