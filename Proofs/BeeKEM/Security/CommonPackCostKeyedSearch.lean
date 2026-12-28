module

public import Proofs.BeeKEM.Security.CommonPackCostKeyed
public import Proofs.BeeKEM.Security.CommonKeyedSearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Select.Meter (register register_value register_steps)
open Pack.Meter (replay_log replay_value replay_steps replayCost replay_poly Locator)

variable {P : Suite} {σ : Type} {m q h B n p u : Nat}
    {D : Policy P m q h B}

def cache (N : Mask m q) : Tick (Mask m q) :=
  let init := Cost.Path.table fun a ↦ ⟨N.initial a,10⟩
  let flags := Cost.Path.table fun s ↦ ⟨N.row s,14⟩
  ⟨⟨init.value,flags.value⟩,init.steps+flags.steps+3⟩

theorem cache_value (N : Mask m q) : (cache N).value = N := by
  simp only [cache,table_value]

def cacheCost (m q : Nat) := fillBound (m+1) 10 + fillBound (q+1) 14 + 3

theorem cache_steps (N : Mask m q) : (cache N).steps ≤ cacheCost m q :=
  Nat.add_le_add_right (Nat.add_le_add
    (table_steps (p := 10) (fun _ ↦ le_rfl)) (table_steps (p := 14) (fun _ ↦ le_rfl))) 3

namespace Routine

variable (V : Routine D) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Tagged P m n q σ) (pad : Bits n) (j : Slot q) (b : Bool) (i : Fin B)
    (v : Input P n m q h) (a : Coord m q → Bool)

def update : Coord m q → Tick Bool
  | .inl x =>
    let N := cache (unpack a)
    let tab := register N.value j v.pool v.side.1.1.1 v.frames
    let y := (V.online tab.value).initial i x
    ⟨y.value,N.steps+tab.steps+y.steps+6⟩
  | .inr s =>
    let N := cache (partialMask s (unpack a))
    let tab := register N.value j v.pool v.side.1.1.1 v.frames
    let tr := Pack.Meter.replay N.value hh g fill k pad A j b v
    let y := (V.online tab.value).decision V.slice tr.value i s
    ⟨y.value,N.steps+tab.steps+tr.steps+y.steps+9⟩

theorem update_value (c : Coord m q) :
    (V.update hh g fill k A pad j b i v a c).value =
      Policy.next (fun _ ↦ D) hh g fill k (Actor.select A) pad j b i v a c := by
  cases c with
  | inl x =>
    simp only [update,cache_value,register_value,Pack.Meter.Routine.initial_value]
    rfl
  | inr s =>
    simp only [update,cache_value,register_value,replay_value,Pack.Meter.Routine.decision_value]
    rfl

def stepCost (m q h p u : Nat) :=
  cacheCost m q + (count m q h*19+3) + replayCost q h (count m q h) u + (p+p+3) + 9

theorem update_steps (limit : V.Within p) (active : Actor.Fits A u) (c : Coord m q) :
    (V.update hh g fill k A pad j b i v a c).steps ≤ stepCost m q h p u := by
  cases c with
  | inl x =>
    have keys := Nat.add_le_add (cache_steps (unpack a))
      (register_steps (cache (unpack a)).value j v.pool v.side.1.1.1 v.frames)
    have y := (V.online_within (register (cache (unpack a)).value j v.pool
      v.side.1.1.1 v.frames).value limit).initial i x
    simp only [update,stepCost]
    omega
  | inr s =>
    let N := cache (partialMask s (unpack a))
    let tab := register N.value j v.pool v.side.1.1.1 v.frames
    let tr := Pack.Meter.replay N.value hh g fill k pad A j b v
    have log := replay_log N.value hh g fill k pad A j b v
    have keys := Nat.add_le_add (cache_steps (partialMask s (unpack a)))
      (register_steps N.value j v.pool v.side.1.1.1 v.frames)
    have fee := replay_steps N.value hh g fill k pad A j b v active
    have y := (V.online tab.value).decision_steps V.slice tr.value i s
      (V.online_within tab.value limit) limit.slice log.1 log.2
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add keys fee) y) 9

def cells : Pack.Meter.Cells Policy.start
    (Policy.next (fun _ ↦ D) hh g fill k (Actor.select A) pad) where
  first _ _ _ _ _ := ⟨false,1⟩
  first_value _ _ _ _ _ := rfl
  step := V.update hh g fill k A pad
  step_value := V.update_value hh g fill k A pad

theorem cells_within (limit : V.Within p) (active : Actor.Fits A u) :
    (V.cells hh g fill k A pad).Within (stepCost m q h p u) where
  first _ _ _ _ _ := by change 1 ≤ stepCost m q h p u; unfold stepCost; omega
  step j b i v a c := V.update_steps hh g fill k A pad j b i v a limit active c

def locator : Locator (Policy.search (fun _ ↦ D) hh g fill k (Actor.select A) pad).decoder :=
  Pack.Meter.coords (V.cells hh g fill k A pad) (m+1+(q+1))

def scanCost (m q h p u : Nat) :=
  Pack.Meter.cost (m+1+(q+1)) (stepCost m q h p u) (m+1+(q+1))

theorem locator_within (limit : V.Within p) (active : Actor.Fits A u) :
    (V.locator hh g fill k A pad).Within (scanCost m q h p u) :=
  Pack.Meter.coords_within _ (V.cells_within hh g fill k A pad limit active) _

theorem scanCost_poly {m q h p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ scanCost (m z) (q z) (h z) (p z) (u z)) :=
  let names := pm.add (PolyBound.const 1)
  let slots := pq.add (PolyBound.const 1)
  let w := names.add slots
  let a := ((fill_poly names (PolyBound.const 10)).add
    (fill_poly slots (PolyBound.const 14))).add (PolyBound.const 3)
  let total := sizes_poly pm pq ph
  let keys := (total.mul (PolyBound.const 19)).add (PolyBound.const 3)
  let play := replay_poly pq ph total pu
  let step := (((a.add keys).add play).add ((pp.add pp).add (PolyBound.const 3))).add
    (PolyBound.const 9)
  Pack.Meter.cost_poly w step w

end Routine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
