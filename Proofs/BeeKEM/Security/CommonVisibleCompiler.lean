module

public import Proofs.BeeKEM.Security.CommonVisibleCode
public import Proofs.BeeKEM.Security.CommonVisibleTests
public import Proofs.BeeKEM.Security.CommonCostVisible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {I : Nat → Type} {P : Nat → Suite} {m q h L s u : Nat → Nat}

abbrev PlainSheets (I : Nat → Type) (m q h L s : Nat → Nat) :=
  ∀ z : Nat, Nat → Code (I z) Empty (m z) (q z) (h z) (L z) (s z)

abbrev TagSheets (I : Nat → Type) (m q h L s : Nat → Nat) :=
  ∀ z : Nat, Nat → Code (I z) (Slot (q z)) (m z) (q z) (h z) (L z) (s z)

variable (C : PlainSheets I m q h L s) (D : TagSheets I m q h L s)
    (T : ∀ z, Tests (P z) (I z))

def plain : PlainCatalogs P m q h L :=
  fun z k ↦ (C z k).catalog (T z) Empty.elim

def tagged : TagCatalogs P m q h L :=
  fun z k ↦ (D z k).catalog (T z)

def plainPrograms : Route.Meter.Implement (branches (plain C T)) :=
  fun z k ↦ program ((C z k).build (T z) Empty.elim) k

def tagPrograms : Route.Meter.Implement (variants (tagged D T)) :=
  fun z k x ↦ program ((D z k).build (T z) x.1) k x.2

def plainChoice (z k : Nat) (r : Fin (L z)) :
    Meter.Plain (pickRaw (plain C T) z k r) :=
  raw ((C z k).build (T z) Empty.elim) k r

def tagChoice (z k : Nat) (r : Fin (L z)) :
    Meter.Exported (pickFlex (tagged D T) z k r) :=
  fun now ↦ flex k r now ((D z k).build (T z))

def buildCost (m q s u : Nat → Nat) := fun z ↦ Code.price (m z) (q z) (s z) (u z)

def checkCost (m q L s u : Nat → Nat) :=
  fun z ↦ Source.price (m z) (q z) (L z) (buildCost m q s u z) 1

def plainCost (m q h s u : Nat → Nat) :=
  fun z ↦ work (m z) (q z) (h z) (buildCost m q s u z) (Rule.rounds (m z) (q z))

def tagCost (m q h s u : Nat → Nat) :=
  fun z ↦ fee (m z) (q z) (h z) (buildCost m q s u z)

section Cost

variable (ok : ∀ z, Cheap (T z) (u z))
include ok

theorem plain_programs : Route.Meter.Bounded (plainPrograms C T) (checkCost m q L s u) :=
  fun z k _ t ↦ program_bound _ k t ((C z k).within (T z) Empty.elim (ok z))

theorem tag_programs : Route.Meter.Bounded (tagPrograms D T) (checkCost m q L s u) :=
  fun z k _ t ↦ program_bound _ k t.2 ((D z k).within (T z) t.1 (ok z))

theorem plain_choice (z k : Nat) (r : Fin (L z)) (now : KeyRow (P z) (h z)) :
    (plainChoice C T z k r now).Within (plainCost m q h s u z) :=
  raw_bound _ k r now ((C z k).within (T z) Empty.elim (ok z))

theorem tag_choice (z k : Nat) (r : Fin (L z)) (now : KeyRow (P z) (h z)) :
    (tagChoice D T z k r now).Within (tagCost m q h s u z) :=
  flex_bound k r now _ (fun a ↦ (D z k).within (T z) a (ok z))

end Cost

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (ps : PolyBound s) (pu : PolyBound u)
include pm pq ps pu

theorem check_poly (pl : PolyBound L) : PolyBound (checkCost m q L s u) :=
  Source.price_poly pm pq pl (Code.price_poly pm pq ps pu) (PolyBound.const 1)

include ph

theorem plain_poly : PolyBound (plainCost m q h s u) :=
  work_poly pm pq ph (Code.price_poly pm pq ps pu)

theorem tag_poly : PolyBound (tagCost m q h s u) :=
  fee_poly pm pq ph (Code.price_poly pm pq ps pu)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
