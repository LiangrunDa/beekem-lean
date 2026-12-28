module

public import Proofs.BeeKEM.Security.LotteryCostRetryWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open Cost (Tick)
open Cost.Path (table_steps table_value)
open Meter.Log (fillBound fill_poly)
open Neighborhood (Coord value)

variable {m q w L u p : Nat}

structure Catalog (C : Menu m q w) where
  build : Slot q → Fin w → Tick (Mask m q)
  correct : ∀ i r, (build i r).value = C.mask i r

structure Program (J : Menus m q u L) where
  fetch : Fin u → Tick (Menu m q L)
  correct : ∀ s, (fetch s).value = J s

def Program.Within {J : Menus m q u L} (V : Program J) (p : Nat) :=
  ∀ s, (V.fetch s).steps ≤ p

namespace Catalog

variable {C : Menu m q w}

def Within (U : Catalog C) (p : Nat) := ∀ i r, (U.build i r).steps ≤ p

section Bits

variable (entry : Slot q → Fin w → Coord m q → Tick Bool)
    (ok : ∀ i r c, (entry i r c).value = value (C.mask i r) c)

def cache (i : Slot q) (r : Fin w) : Tick (Mask m q) :=
  let users := Cost.Path.table fun a ↦ entry i r (.inl a)
  let rows := Cost.Path.table fun j ↦ entry i r (.inr j)
  ⟨⟨users.value,rows.value⟩,users.steps + rows.steps + 2⟩

def ofBits : Catalog C where
  build := cache entry
  correct i r := by simp only [cache, table_value, ok]; rfl

def bitBound (m q p : Nat) := fillBound (m+1) p + fillBound (q+1) p + 2

theorem ofBits_within (price : ∀ i r c, (entry i r c).steps ≤ p) :
    (ofBits entry ok).Within (bitBound m q p) := by
  intro i r
  apply Nat.add_le_add_right _ 2
  exact Nat.add_le_add (table_steps fun a ↦ price i r (.inl a))
    (table_steps fun j ↦ price i r (.inr j))

theorem bit_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ bitBound (m z) (q z) (p z)) :=
  let one := PolyBound.const 1
  ((fill_poly (pm.add one) pp).add (fill_poly (pq.add one) pp)).add (PolyBound.const 2)

end Bits

variable (U : Catalog C) (pos : 0 < L) (s : Fin (w^L))

def indices : Tick (Fin L → Fin w) :=
  Cost.Path.table fun j ↦ ⟨finFunctionFinEquiv.symm s j, 8⟩

theorem index_value (j : Fin L) :
    ((indices s).value j).val = s.val / w^j.val % w := by
  rw [indices, table_value]
  rfl

def masks : Tick (Slot q → Fin L → Mask m q) :=
  let ids := indices s
  let rows := Cost.Path.table fun i ↦ Cost.Path.table fun j ↦ U.build i (ids.value j)
  ⟨rows.value, ids.steps + rows.steps + 3⟩

theorem masks_value : (masks U s).value = fun i j ↦ C.mask i (finFunctionFinEquiv.symm s j) := by
  simp only [masks, indices, table_value, U.correct]

def fetch : Tick (Menu m q L) :=
  let a := masks U s
  let menu : Menu m q L := {
    mask := a.value
    active := fun i j ↦ by
      rw [show a.value = _ from masks_value U s]
      exact C.active _ _
    fallback := ⟨0,pos⟩ }
  ⟨menu, a.steps + 3⟩

theorem fetch_value : (fetch U pos s).value = table C pos s := by
  simp only [fetch, table, masks_value]

def price (q L p : Nat) :=
  fillBound L 8 + fillBound (q+1) (fillBound L p) + 3 + 3

theorem fetch_steps (cost : U.Within p) : (fetch U pos s).steps ≤ price q L p := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ 3
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (table_steps fun i ↦
    table_steps fun j ↦ cost i ((indices s).value j))

def program : Program (table C pos) where
  fetch := fetch U pos
  correct := fetch_value U pos

theorem program_within (cost : U.Within p) : (program U pos).Within (price q L p) :=
  fun s ↦ fetch_steps U pos s cost

theorem price_poly {q L p : Nat → Nat} (pq : PolyBound q) (pl : PolyBound L) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (q z) (L z) (p z)) :=
  let ids := fill_poly pl (PolyBound.const 8)
  let masks := fill_poly (pq.add (PolyBound.const 1)) (fill_poly pl pp)
  ((ids.add masks).add (PolyBound.const 3)).add (PolyBound.const 3)

end Catalog
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
