module

public import Proofs.BeeKEM.Security.CommonCostRouteDispatch
public import Proofs.BeeKEM.Security.CommonRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter

open Compile (Source)
open Select.Meter.Log (fillBound)
open Cost (Tick)

structure KeyTable (m q L s : Nat) where
  marks : Vector (Vector Bool (m+1)) L
  rows : Vector (BitsCode (User m) (q+1) s) L
  fallback : Fin L

structure HeaderTable (m q L s : Nat) where
  marks : Vector (BitsCode (Slot q) (m+1) s) L
  rows : Vector (BitsCode (Slot q ⊕ User m) (q+1) s) L
  fallback : Fin L

abbrev Both (P : Suite) (m q : Nat) := Tags P q × Initial P m

variable {P : Suite} {m q L s k h : Nat}

namespace KeyTable

variable (T : KeyTable m q L s) (x : Initial P m)

def mark (j : Fin L) (a : User m) : Bool := (T.marks.get j).get a

def menu : Menu m q L where
  mask j := ⟨T.mark j,BitsCode.read (T.rows.get j) x⟩
  fallback := T.fallback

def source : Source (T.menu x) :=
  Source.byBits (fun j a ↦ ⟨T.mark j a,2⟩) (fun j ↦ BitsCode.bit (T.rows.get j) x)
    (fun _ _ ↦ rfl) (fun j i ↦ BitsCode.bit_value (T.rows.get j) x i)

theorem source_within : (T.source x).Within (Source.cache m q (BitsCode.unit s)) :=
  Source.byBits_within _ _ _ _
    (fun _ _ ↦ Nat.le_add_left 2 (6*s)) (fun j ↦ BitsCode.bit_steps (T.rows.get j) x)

def picker (j : Fin L) : Picker (ignoreTag
    (fromInitial (P := P) (h := h) (q := q) (T.mark j) id)) :=
  byInitial (T.mark j) (fun keys ↦ ⟨keys,1⟩) (fun _ ↦ rfl)

theorem picker_within (j : Fin L) :
    (T.picker (P := P) (h := h) j).Within (firstPrice m 1) :=
  byInitial_price _ _ _ (fun _ ↦ le_rfl)

theorem stable (use : Initial P m → Access m) :
    Uniform (h := h) (initial id) (menus T.menu use k) :=
  stable_initial T.menu use k id

theorem aligned (K : Keys P) (use : Initial P m → Access m) (j : Fin L) :
    RawMatch (h := h) (initial id) (branch (menus T.menu use k) j) K
      (fromInitial (T.mark j) id) :=
  initial_match _ K _ _ fun _ ↦ rfl

end KeyTable

namespace HeaderTable

variable (T : HeaderTable m q L s) (x : Both P m q)

def mark (j : Fin L) (t : Tags P q) : User m → Bool :=
  BitsCode.read (T.marks.get j) t

def menu : Menu m q L where
  mask j := ⟨T.mark j x.1,BitsCode.read (T.rows.get j) (Sum.elim x.1 x.2)⟩
  fallback := T.fallback

def source : Source (T.menu x) :=
  Source.byBits (fun j ↦ BitsCode.bit (T.marks.get j) x.1)
    (fun j ↦ BitsCode.bit (T.rows.get j) (Sum.elim x.1 x.2))
    (fun j i ↦ BitsCode.bit_value (T.marks.get j) x.1 i)
    (fun j i ↦ BitsCode.bit_value (T.rows.get j) (Sum.elim x.1 x.2) i)

theorem source_within : (T.source x).Within (Source.cache m q (BitsCode.unit s)) :=
  Source.byBits_within _ _ _ _ (fun j ↦ BitsCode.bit_steps (T.marks.get j) x.1)
    (fun j ↦ BitsCode.bit_steps (T.rows.get j) (Sum.elim x.1 x.2))

def picker (j : Fin L) : Picker (h := h) (P := P) (fromHeader (T.mark j) Prod.mk) :=
  byHeader (BitsCode.execute (T.marks.get j)) (fun t y ↦ ⟨(t,y),2⟩)
    (BitsCode.execute_value (T.marks.get j)) (fun _ _ ↦ rfl)

theorem picker_within (j : Fin L) :
    (T.picker (P := P) (h := h) j).Within
      (headerPrice q m (fillBound (m+1) (BitsCode.unit s)) 2) :=
  byHeader_price _ _ _ _ (BitsCode.execute_steps (T.marks.get j)) (fun _ _ ↦ le_rfl)

theorem stable (use : Both P m q → Access m) :
    Uniform (h := h) (header Prod.mk) (menus T.menu use k) :=
  stable_header T.menu use k Prod.mk

theorem aligned (K : Keys P) (use : Both P m q → Access m) (j : Fin L) :
    FlexMatch (h := h) (header Prod.mk) (branch (menus T.menu use k) j) K
      (fromHeader (T.mark j) Prod.mk) :=
  header_match _ K _ _ fun _ _ ↦ rfl

end HeaderTable

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter
