module

public import Proofs.BeeKEM.Security.PhaseLearningColorCostSignal
public import Proofs.BeeKEM.Security.LotteryCostWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling)
open Pack.Labeling (Site Limits Palette Buckets)
open Pack.Meter (Slicer)
open HeldOut (Trace)
open Cost (Tick ViewBound scanBound scan_poly)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (close close_value closeBound close_steps close_poly)
open Teach.Meter (Code Grouping)
open Lottery.AddressSampler (rank encode encode_value encode_steps)

open Select.Meter.Log (Tables extract extract_value extract_steps extractBound extract_poly records)
open Lottery.Audit (wallet wallet_steps wallet_value walletBound wallet_poly)

variable {m q d n p u W : Nat} {F : Feature m q W}

structure Entry (m q : Nat) where
  site : Site m q
  low : Bool
  high : Bool

abbrev Sheet (m q : Nat) := Coord m q → Entry m q

def sheet (L : Limits m q) : Sheet m q := fun c ↦ ⟨L.atSite c,L.low c,L.high c⟩

def singleton (c : Coord m q) : Mask m q :=
  ⟨fun x ↦ decide (c = .inl x),fun j ↦ decide (c = .inr j)⟩

theorem singleton_value (v : Trace m) (k : Nat) (c : Coord m q) :
    Scan.outsideWallet (singleton c) v.log k = Labeling.permitted k v c := by
  rw [Bool.eq_iff_iff,Scan.outsideWallet_iff]
  cases c with
  | inl x =>
    rw [Labeling.permitted_initial]
    constructor
    · exact fun ok z leak ↦ (ok x z leak).1 (by simp [singleton])
    intro ok y z leak
    constructor
    · intro on
      have eq : x = y := Sum.inl.inj (of_decide_eq_true on)
      subst y
      exact ok z leak
    intro j on
    simp [singleton] at on
  | inr i =>
    rw [Labeling.permitted_row]
    constructor
    · exact fun ok x z leak ↦ (ok x z leak).2 i (by simp [singleton])
    intro ok x z leak
    constructor
    · intro on
      simp [singleton] at on
    intro j on
    have eq : i = j := Sum.inr.inj (of_decide_eq_true on)
    subst j
    exact ok x z leak

variable (D : Feature.Program F) (k : Nat) (v : Trace m)

def atSite : Coord m q → Tick (Site m q)
  | .inl x => ⟨.inl x,2⟩
  | .inr j =>
    let pre := Slicer.through.take j v.log
    let tag := D.run j pre.value
    ⟨.inr (j,Feature.key m tag.value),pre.steps+tag.steps+5⟩

theorem atSite_value (c : Coord m q) :
    (atSite D v c).value = (limits F k v).atSite c := by
  cases c with
  | inl => rfl
  | inr => simp only [atSite,Slicer.value,D.value]; rfl

theorem atSite_steps (fast : D.Within p) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) (c : Coord m q) :
    (atSite D v c).steps ≤ Slicer.price q + p + 5 := by
  cases c with
  | inl => exact (show 2 ≤ 5 from by decide).trans (Nat.le_add_left _ _)
  | inr j =>
    obtain ⟨l,h⟩ := Slicer.through.limits j v.log len views
    exact Nat.add_le_add_right (Nat.add_le_add
      (Slicer.through_within j v.log len views) (fast j _ l h)) 5

def entry (M : Mask m q) (r : Tables m) (c : Coord m q) : Tick (Entry m q) :=
  let pos := atSite D v c
  let allow := wallet (singleton c) r k
  ⟨⟨pos.value,value M c,allow.value⟩,pos.steps+allow.steps+8⟩

def width (m q : Nat) := (m+1)+(q+1)

def load : Tick (Sheet m q) :=
  let need := close q v
  let log := extract v.log
  let cache := Cost.Path.table (fun i : Fin (width m q) ↦
    entry D k v need.value log.value (finSumFinEquiv.symm i))
  ⟨fun c ↦ cache.value (finSumFinEquiv c),need.steps+log.steps+cache.steps+4⟩

theorem load_value : (load D k v).value = sheet (limits F k v) := by
  funext c
  simp only [load,table_value,Equiv.symm_apply_apply,entry,atSite_value D k v,
    close_value,extract_value,wallet_value,singleton_value,← least_eq]
  rfl

def loadCost (m q p : Nat) :=
  closeBound m q (q+1) + extractBound (q+1) +
    fillBound (width m q) (Slicer.price q + p + 5 + walletBound q (q+1) + 8) + 4

theorem load_steps (cheap : D.Within p) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) : (load D k v).steps ≤ loadCost m q p := by
  have fit : Select.Meter.Log.Fits (extract v.log).value (q+1) := by
    rw [extract_value]
    exact Select.Meter.Log.fits len views
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (Nat.add_le_add (close_steps q v len views) (extract_steps len))
  apply table_steps
  intro i
  apply Nat.add_le_add_right _ 8
  exact Nat.add_le_add (atSite_steps D v cheap len views _) (wallet_steps _ _ k fit)

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

theorem load_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) : PolyBound (fun z ↦ loadCost (m z) (q z) (p z)) :=
  let n := pq.add (PolyBound.const 1)
  let step := ((((Slicer.price_poly pq).add pp).add (PolyBound.const 5)).add
    (wallet_poly pq n)).add (PolyBound.const 8)
  (((close_poly pm pq n).add (extract_poly n)).add (fill_poly (width_poly pm pq) step)).add
    (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter.Color
