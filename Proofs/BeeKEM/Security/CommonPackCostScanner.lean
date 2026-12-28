module

public import Proofs.BeeKEM.Security.CommonPackCostSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)

namespace Scanner

variable {P : Suite} {σ : Type} {n m q h B u c p : Nat}
    {D : ScanRows P n m q h B} {cut : Slice m q}
    (V : Scanner D) (T : Slicer cut) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (pad : Bits n)
    (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h)
    (xs : Slot q → Bool) (s : Slot q)

def prepare : Tick (Mask m q) :=
  let names := Cost.Path.table (V.initial j b i v)
  let flags := Cost.Path.table fun t ↦ ⟨if t < s then xs t else false,5⟩
  ⟨⟨names.value,flags.value⟩,names.steps+flags.steps+3⟩

theorem prepare_value :
    (V.prepare j b i v xs s).value = partialMask s ⟨D.initial j b i v,xs⟩ := by
  simp only [prepare,table_value,initial_value,partialMask]

def maskCost (m q p : Nat) := fillBound (m+1) p + fillBound (q+1) 5 + 3

theorem prepare_steps (cheap : V.Within p) :
    (V.prepare j b i v xs s).steps ≤ maskCost m q p := by
  simp only [prepare,maskCost]
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add (table_steps (cheap.initial j b i v))
  apply table_steps
  exact fun _ ↦ le_rfl

def update : Tick Bool :=
  let mask := V.prepare j b i v xs s
  let trace := replay mask.value hh g fill k pad A j b v
  let window := T.take s trace.value.log
  let y := V.read j b i v s window.value
  ⟨y.value,mask.steps+trace.steps+window.steps+y.steps+9⟩

theorem update_value :
    (V.update T hh g fill k A pad j b i v xs s).value =
      D.nextWith cut hh g fill k (Actor.select A) pad j b i v xs s := by
  simp only [update,prepare_value,replay_value,T.value,V.read_value,ScanRows.nextWith]

def stepCost (m q h p c u : Nat) :=
  maskCost m q p + replayCost q h (count m q h) u + c + p + 9

theorem update_steps (cheap : V.Within p) (clip : T.Within c) (active : Actor.Fits A u) :
    (V.update T hh g fill k A pad j b i v xs s).steps ≤ stepCost m q h p c u := by
  have log := replay_log (V.prepare j b i v xs s).value hh g fill k pad A j b v
  have bounds := T.limits s _ log.1 log.2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (V.prepare_steps j b i v xs s cheap) (replay_steps _ hh g fill k pad A j b v active))
    (clip s _ log.1 log.2)) (cheap.read j b i v s _ bounds.1 bounds.2)) 9

def cells : Cells ScanRows.start (D.nextWith cut hh g fill k (Actor.select A) pad) where
  first _ _ _ _ _ := ⟨false,1⟩
  first_value _ _ _ _ _ := rfl
  step := V.update T hh g fill k A pad
  step_value := V.update_value T hh g fill k A pad

theorem cells_within (cheap : V.Within p) (clip : T.Within c) (active : Actor.Fits A u) :
    (V.cells T hh g fill k A pad).Within (stepCost m q h p c u) where
  first _ _ _ _ _ := by change 1 ≤ stepCost m q h p c u; unfold stepCost; omega
  step j b i v xs s := V.update_steps T hh g fill k A pad j b i v xs s cheap clip active

def locator : Locator (D.searchWith cut hh g fill k (Actor.select A) pad).decoder :=
  rows (V.cells T hh g fill k A pad) (q+1)

def price (m q h p c u : Nat) := Meter.cost (q+1) (stepCost m q h p c u) (q+1)

theorem locator_within (cheap : V.Within p) (clip : T.Within c) (active : Actor.Fits A u) :
    (V.locator T hh g fill k A pad).Within (price m q h p c u) :=
  rows_within _ (V.cells_within T hh g fill k A pad cheap clip active) (q+1)

theorem price_poly {m q h p c u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pc : PolyBound c) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (h z) (p z) (c z) (u z)) :=
  let w := pq.add (PolyBound.const 1)
  let mask := ((fill_poly (pm.add (PolyBound.const 1)) pp).add
    (fill_poly w (PolyBound.const 5))).add (PolyBound.const 3)
  let play := replay_poly pq ph (sizes_poly pm pq ph) pu
  Meter.cost_poly w ((((mask.add play).add pc).add pp).add (PolyBound.const 9)) w

end Scanner

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
