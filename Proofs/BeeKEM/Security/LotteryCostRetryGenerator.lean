module

public import Proofs.BeeKEM.Security.LotteryCostRetryEndpoint
public import Proofs.BeeKEM.Security.RetryWitness

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open Cost (Tick)
open Cost.Path (table_steps table_value)
open Meter.Log (fillBound fill_poly)

section One

variable {m q L w p : Nat} {G : Generator m q L w}

structure Entry (G : Generator m q L w) where
  build : Slot q → Fin L → (Fin w → Bool) → Tick (Mask m q)
  correct : ∀ i j x, (build i j x).value = G.build i j x

namespace Entry

variable (U : Entry G)

def Within (p : Nat) := ∀ i j x, (U.build i j x).steps ≤ p

def unpack (r : Fin (2^w)) : Tick (Fin w → Bool) :=
  Cost.Path.table fun j ↦ ⟨bits w r j, 8⟩

theorem unpack_value (r : Fin (2^w)) : (unpack r).value = bits w r := by
  simp only [unpack, table_value]

theorem unpack_bit (r : Fin (2^w)) (j : Fin w) : (unpack r).value j =
    finTwoEquiv ⟨r.val / 2^j.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  rw [unpack_value]
  rfl

def run (i : Slot q) (r : Fin (L*2^w)) : Tick (Mask m q) :=
  let z := finProdFinEquiv.symm r
  let random := unpack z.2
  let out := U.build i z.1 random.value
  ⟨out.value, random.steps + out.steps + 8⟩

theorem run_value (i : Slot q) (r : Fin (L*2^w)) :
    (U.run i r).value = G.menu.mask i r := by
  simp only [run, U.correct, unpack_value, Generator.menu]

def catalog : Catalog G.menu where
  build := U.run
  correct := U.run_value

def price (w p : Nat) := fillBound w 8 + p + 8

theorem catalog_within (cost : U.Within p) : U.catalog.Within (price w p) := by
  intro i r
  apply Nat.add_le_add_right _ 8
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (cost _ _ _)

theorem price_poly {w p : Nat → Nat} (pw : PolyBound w) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (w z) (p z)) :=
  let eight := PolyBound.const 8
  ((fill_poly pw eight).add pp).add eight

end Entry

variable (F : Sharing.Profiles m q L) (pos : 0 < L)

def layoutEntry : Entry (layout F pos) where
  build i j x :=
    let mask := Cover.mask i ((F i j).read (read m q x))
    let users := Cost.Path.table fun a ↦ ⟨mask.initial a, 17⟩
    let slots := Cost.Path.table fun e ↦ ⟨mask.row e, 21⟩
    ⟨⟨users.value,slots.value⟩,users.steps + slots.steps + 8⟩
  correct i j x := by simp only [table_value, layout]

theorem layout_within : (layoutEntry F pos).Within (Sharing.Compile.buildBound m q) := by
  intro i j x
  apply Nat.add_le_add_right _ 8
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (table_steps fun _ ↦ le_rfl)

end One

variable {m q L w p d : Nat → Nat} {G : Generators m q L w}

abbrev Entries (G : Generators m q L w) := ∀ z k, Entry (G z k)

def Within (U : Entries G) (p : Nat → Nat) :=
  ∀ z k, 1 ≤ k → (U z k).Within (p z)

def catalogs (U : Entries G) : Catalogs (options G) := fun z k ↦ (U z k).catalog

theorem costed {U : Entries G} (ok : Within U p) :
    Costed (catalogs U) (fun z ↦ Entry.price (w z) (p z)) :=
  fun z k pos ↦ (U z k).catalog_within (ok z k pos)

theorem short_options (pl : PolyBound L) (pw : PolyBound w) :
    Short (fun z ↦ L z * 2^w z) :=
  Short.mul pl.clog_two (Lottery.short_pow pw)

theorem positive (G : Generators m q L w) (d : Nat → Nat) :
    ∀ z, 0 < L z * 2^d z :=
  fun z ↦ Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) (G z 0).fallback.isLt) (by positivity)

def trials (U : Entries G) (d : Nat → Nat) :
    Engine (drawsFor (options G) (positive G d)) :=
  menus (catalogs U) (positive G d)

def tables (F : Sharing.Tables m q L) (pos : ∀ z, 0 < L z) : Entries (layouts F pos) :=
  fun z k ↦ layoutEntry (F z k) (pos z)

theorem tables_within (F : Sharing.Tables m q L) (pos : ∀ z, 0 < L z) :
    Within (tables F pos) (fun z ↦ Sharing.Compile.buildBound (m z) (q z)) :=
  fun z k _ ↦ layout_within (F z k) (pos z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
