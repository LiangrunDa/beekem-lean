module

public import Proofs.BeeKEM.Security.LotteryCostScriptRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script

open IdealSecret
open Meter.Actor (DerivedCode RawPrice FlexPrice)
open Retry.Compile (tables catalogs menus price Entry)

abbrev Tables (m bits q : Nat → Nat) := ∀ z, TableCode (m z) (bits z) (q z)
abbrev Groups (m : Nat → Nat) := ∀ z, Flags (m z)
abbrev States (P : Nat → Suite) (m bits q : Nat → Nat) :=
  fun z ↦ State (P z) (m z) (bits z) (q z)

variable {m bits q h : Nat → Nat}
variable (P : Nat → Suite) (T : Tables m bits q) (f : Groups m)

def rawCode : Meter.Actor.Original P bits m (States P m bits q) := fun z ↦ code (T z) none

def flexCode : DerivedCode P bits m q (States P m bits q) := fun z ↦ tagged (P z) (T z)

def Valid : Prop := ∀ z, valid (T z) (f z) = true

theorem rawPrice : RawPrice q (fun z ↦ bound (q z)) (rawCode P T) :=
  fun z ↦ within (T z) none

theorem flexPrice : FlexPrice (fun z ↦ bound (q z)) (flexCode P T) :=
  fun z ↦ fits (P z) (T z)

section Policies

variable (m q : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z))

def rawPolicy : RawPolicy P bits m (States P m bits q) where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = e ∧ b = fill ∧ c = pad
  player A := ∃ u : Tables m bits q, rawCode P u = A

def flexPolicy : FlexPolicy P bits m q (States P m bits q) where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = enc ∧ b = fill ∧ c = pad
  player A := ∃ u : Tables m bits q, flexCode P u = A

variable {m q} (u : Tables m bits q)

theorem rawAllowed (pq : PolyBound q) :
    RawPolicy.Allowed (rawPolicy P m q e fill pad) q (rawCode P u) :=
  ⟨⟨u,rfl⟩,_,bound_poly pq,rawPrice P u⟩

theorem flexAllowed (pq : PolyBound q) :
    FlexPolicy.Allowed (flexPolicy P m q enc fill pad) (flexCode P u) :=
  ⟨⟨u,rfl⟩,_,bound_poly pq,flexPrice P u⟩

end Policies

def two : Nat → Nat := fun _ ↦ 2
theorem two_pos : ∀ z, 0 < two z := fun _ ↦ Nat.succ_pos _
theorem two_poly : PolyBound two := PolyBound.const 2

def layouts (q : Nat → Nat) : Sharing.Tables m q two := fun z _ ↦ profiles (f z) (q z)

def size (m q : Nat → Nat) := fun z ↦ 2 * 2 ^ (m z + 1 + (q z + 1))

def options (q : Nat → Nat) : Meter.Menus m q (size m q) :=
  Retry.options (Retry.layouts (layouts f q) two_pos)

def catalog (q : Nat → Nat) : Retry.Compile.Catalogs (options f q) :=
  catalogs (tables (layouts f q) two_pos)

def engine (q : Nat → Nat) := menus (catalog f q) two_pos

def item (m q : Nat → Nat) := fun z ↦ Entry.price (m z + 1 + (q z + 1))
  (Sharing.Compile.buildBound (m z) (q z))

theorem costed (q : Nat → Nat) : Retry.Compile.Costed (catalog f q) (item m q) :=
  Retry.Compile.costed (Retry.Compile.tables_within (layouts f q) two_pos)

theorem item_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (item m q) :=
  Entry.price_poly (Sharing.Compile.width_poly pm pq) (Sharing.Compile.build_poly pm pq)

theorem short (pm : PolyBound m) (pq : PolyBound q) : Short (size m q) :=
  Retry.Compile.short_options two_poly (Sharing.Compile.width_poly pm pq)

def menuCost (m q : Nat → Nat) := price q two (item m q)

theorem menu_bound (q : Nat → Nat) :
    Retry.Compile.Engine.Bounded (engine f q) (menuCost m q) :=
  Retry.Compile.bounded two_pos (costed f q)

theorem menu_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (menuCost m q) :=
  Retry.Compile.price_poly pq two_poly (item_poly pm pq)

def replayCost (m q h : Nat → Nat) := Retry.Compile.Engine.cost m q h (Retry.length two)
  (menuCost m q) (fun z ↦ bound (q z))

theorem replay_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (replayCost m q h) :=
  Retry.Compile.Engine.cost_poly pm pq ph (Retry.length_poly two_poly)
    (menu_poly pm pq) (bound_poly pq)

variable {P} (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z))

theorem raw_bounded : RawGroups.Bounded
    (Retry.Compile.Engine.rawDevices (engine f q) hh e fill (rawCode P T) pad)
    (replayCost m q h) :=
  Retry.Compile.Engine.raw_bounded (engine f q) hh e fill (rawCode P T) pad (menu_bound f q) (rawPrice P T)

theorem flex_bounded : FlexGroups.Bounded
    (Retry.Compile.Engine.flexDevices (engine f q) hh enc fill (flexCode P T) pad)
    (replayCost m q h) :=
  Retry.Compile.Engine.flex_bounded (engine f q) hh enc fill (flexCode P T) pad (menu_bound f q) (flexPrice P T)

def advice {m n q : Nat} (u : TableCode m n q) :=
  (m+1) + ∑ i, (6 * (u.get i).guard.length + 12)

def capacity (m q : Nat) := (m+1)+(q+2)*(6*(q+2)+12)

theorem advice_le {m n q : Nat} (u : TableCode m n q) :
    advice u ≤ capacity m q := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin (q+2), (6*(q+2)+12) :=
      Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 6 (u.get i).short) 12
    _ = _ := by simp

theorem advice_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ capacity (m z) (q z)) :=
  let N := pq.add (PolyBound.const 2)
  (pm.add (PolyBound.const 1)).add (N.mul (((PolyBound.const 6).mul N).add (PolyBound.const 12)))

theorem raw_timed (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    Retry.Compile.Timed hh fill (fun z ↦ plain (e z)) pad
      (Audit.original q (rawCode P T)) (catalog f q) two_pos :=
  Retry.Compile.timed _ _ _ _ _ _ _ pm pq ph (short pm pq) two_poly (item_poly pm pq)
    (costed f q) ⟨_,bound_poly pq,Audit.original_price (rawPrice P T)⟩

theorem flex_timed (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    Retry.Compile.Timed hh fill (fun z ↦ derived (enc z)) pad
      (flexCode P T) (catalog f q) two_pos :=
  Retry.Compile.timed _ _ _ _ _ _ _ pm pq ph (short pm pq) two_poly (item_poly pm pq)
    (costed f q) ⟨_,bound_poly pq,flexPrice P T⟩

theorem costs (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    (∃ p, PolyBound p ∧ ∀ z, advice (T z) ≤ p z) ∧
    (∃ p, PolyBound p ∧ Retry.Compile.Engine.Bounded (engine f q) p) ∧
    (∃ p, PolyBound p ∧
      RawGroups.Bounded
        (Retry.Compile.Engine.rawDevices (engine f q) hh e fill (rawCode P T) pad) p ∧
      FlexGroups.Bounded
        (Retry.Compile.Engine.flexDevices (engine f q) hh enc fill (flexCode P T) pad) p) ∧
    Retry.Compile.Timed hh fill (fun z ↦ plain (e z)) pad
      (Audit.original q (rawCode P T)) (catalog f q) two_pos ∧
    Retry.Compile.Timed hh fill (fun z ↦ derived (enc z)) pad
      (flexCode P T) (catalog f q) two_pos :=
  ⟨⟨_,advice_poly pm pq,fun z ↦ advice_le (T z)⟩, ⟨_,menu_poly pm pq,menu_bound f q⟩,
   ⟨_,replay_poly pm pq ph,raw_bounded T f hh e fill pad,flex_bounded T f hh enc fill pad⟩,
   raw_timed T f hh e fill pad pm pq ph,flex_timed T f hh enc fill pad pm pq ph⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script
