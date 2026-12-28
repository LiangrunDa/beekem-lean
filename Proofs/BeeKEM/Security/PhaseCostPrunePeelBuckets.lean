module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeelProduct
public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelBuckets
public import Proofs.BeeKEM.Security.PhaseLearningColorCostBucket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost (Tick scanBound scan_poly)
open Joint.Meter.Color (Sheet Lookup sheet change width_poly load load_steps
  load_value loadCost load_poly)
open Joint.Meter.Color.Program (mark mark_value mark_steps markCost)
open Select.Meter.Log (some_value)
open Pack.Labeling (coords length_coords)

variable {m q d s p W : Nat} {F : Feature m q W} {D : Buckets m q d} {w : Odds d}

def keep (a : Joint.Meter.Color.Entry m q) (b : Bool) := if b then a.low else !(a.high)

variable (base : Lookup D.base) (addr : Lookup D.bit)

def uses (T : Sheet m q) (i : Fin d) : Tick Bool :=
  let hit := Cost.someOf (coords m q) fun c ↦
    let a := T c
    let b := base.run a.site
    let j := addr.run a.site
    ⟨(change a b.value || keep a b.value) && decide (j.value = some i),b.steps+j.steps+18⟩
  ⟨hit.value,hit.steps+6*Joint.Meter.Color.width m q+1⟩

theorem uses_value (L : Limits m q) (i : Fin d) :
    (uses base addr (sheet L) i).value = Fraction.used D L i := by
  simp only [uses,some_value,base.value,addr.value]
  rfl

def usesCost (m q p : Nat) :=
  scanBound (Joint.Meter.Color.width m q) (p+p+18)+6*Joint.Meter.Color.width m q+1

theorem uses_steps (lo : base.Within p) (hi : addr.Within p) (T : Sheet m q) (i : Fin d) :
    (uses base addr T i).steps ≤ usesCost m q p := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add_right _ (6*Joint.Meter.Color.width m q)
  apply Cost.someOf_steps (length_coords _ _).le
  exact fun _ _ ↦ Nat.add_le_add_right (Nat.add_le_add (lo _) (hi _)) 18

def allow (T : Sheet m q) (i : Fin d) (b : Bool) : Tick Bool :=
  let active := uses base addr T i
  let value := mark base addr T i
  ⟨!active.value || (b == value.value),active.steps+value.steps+4⟩

theorem allow_value (L : Limits m q) (i : Fin d) (b : Bool) :
    (allow base addr (sheet L) i b).value = request D L i b := by
  simp only [allow,uses_value,mark_value,request]

structure Weights (w : Odds d) (s : Nat) where
  read : Fin d → Bool → Tick Nat
  value : ∀ i b, (read i b).value = w.weight i b
  bound : ∀ i, total w i ≤ 2^s

def Weights.fair (d : Nat) : Weights (Product.fair d) 1 :=
  ⟨fun _ _ ↦ ⟨1,1⟩,fun _ _ ↦ rfl,fun _ ↦ le_rfl⟩

def Weights.Within (V : Weights w s) (p : Nat) := ∀ i b, (V.read i b).steps ≤ p

structure Implementation (F : Feature m q W) (D : Buckets m q d) (w : Odds d) (s : Nat) where
  field : Feature.Program F
  base : Lookup D.base
  addr : Lookup D.bit
  weight : Weights w s

variable (V : Implementation F D w s)

def compile (k : Nat) : Source F w s (tests D F k) where
  field := V.field
  weight := V.weight.read
  weight_value := V.weight.value
  bound := V.weight.bound
  build x :=
    let row := load V.field k x
    ⟨allow V.base V.addr row.value,row.steps+2⟩
  gate x i b := by simp only [load_value,allow_value,tests]

structure Implementation.Within (p : Nat) : Prop where
  field : V.field.Within p
  base : V.base.Within p
  addr : V.addr.Within p
  weight : V.weight.Within p

def price (m q p : Nat) :=
  p+(loadCost m q p+2)+(usesCost m q p+markCost m q p p+4)

theorem compile_within (k : Nat) (ok : V.Within p) :
    (compile V k).Within (price m q p) := by
  have own : p ≤ price m q p := by unfold price; omega
  constructor
  · exact fun i xs h v ↦ (ok.field i xs h v).trans own
  · exact fun i b ↦ (ok.weight i b).trans own
  intro x len views
  constructor
  · exact (Nat.add_le_add_right (load_steps V.field k x ok.field len views) 2).trans
      (by unfold price; omega)
  intro i b
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (uses_steps V.base V.addr ok.base ok.addr _ _)
    (mark_steps V.base V.addr ok.base ok.addr _ _)

theorem price_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (p z)) :=
  let n := width_poly pm pq
  let scans := fun j ↦ ((scan_poly n ((pp.add pp).add (PolyBound.const j))).add
    ((PolyBound.const 6).mul n)).add (PolyBound.const 1)
  (pp.add ((load_poly pm pq pp).add (PolyBound.const 2))).add
    (((scans 18).add (scans 14)).add (PolyBound.const 4))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter
