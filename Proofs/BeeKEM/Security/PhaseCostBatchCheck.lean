module

public import Proofs.BeeKEM.Security.PhaseCostBatchIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Joint (Pair combine)
open Pack (Feature Labeling)
open Pack.Labeling (Cache)
open Teach.Closure.Meter (Store Represents precompute precompute_steps prePrice indexPrice index_poly
  compile_value compile_steps lookup_value lookup_steps readPrice read_poly)
open Joint.Meter (Sized filterBoth filterBoth_value filterBoth_steps filterBoth_log filter_poly
  filterCost PairCode)

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly fits
  testAll testAll_value testAll_steps)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)

variable {m q B W t p : Nat} {F : Feature m q W} (D : Feature.Program F) (k : Nat)

def select (T : Cache m q B) (i : Fin B) (v : Trace m) : Tick (Mask m q) :=
  let rows := Cost.Path.table fun s ↦
    let xs := Slicer.through.take s v.log
    let w := D.run s xs.value
    let r := Teach.Closure.Meter.lookup T i s w.value
    ⟨r.value,xs.steps+w.steps+r.steps+4⟩
  let users := Cost.Path.table fun a : User m ↦ ⟨T.initial[i.val][a.val],4⟩
  ⟨⟨users.value,rows.value⟩,rows.steps+users.steps+3⟩

theorem select_value (T : Cache m q B) (i : Fin B) (v : Trace m) :
    (select D T i v).value = (T.online.planWith F.cut).selected i v := by
  simp only [select,table_value,Slicer.value,D.value,lookup_value]
  rfl

def selectPrice (m q t W p : Nat) :=
  fillBound (q+1) (Slicer.price q+p+readPrice t W+4)+fillBound (m+1) 4+3

theorem select_steps (S : Labeling (Fin t) m q B) (i : Fin B) (v : Trace m)
    (fast : D.Within p) (len : v.log.length ≤ q+1) (views : ViewBound v.log (q+1)) :
    (select D S.train i v).steps ≤ selectPrice m q t W p := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add
  · apply table_steps
    intro s
    obtain ⟨l,h⟩ := Slicer.through.limits s v.log len views
    apply Nat.add_le_add_right _ 4
    apply Nat.add_le_add _ (lookup_steps S i s _)
    exact Nat.add_le_add (Slicer.through_within s v.log len views) (fast s _ l h)
  apply table_steps
  intro a
  exact le_rfl

def inspect (T : Cache m q B) (i : Fin B) (v : Trace m) : Tick Bool :=
  let mask := select D T i v
  let table := extract v.log
  let check := wallet mask.value table.value k
  ⟨check.value,mask.steps+table.steps+check.steps+5⟩

theorem inspect_value (T : Cache m q B) (i : Fin B) (v : Trace m) :
    (inspect D k T i v).value =
      Scan.outsideWallet ((T.online.planWith F.cut).selected i v) v.log k := by
  simp only [inspect,select_value,extract_value,wallet_value]

def inspectPrice (m q t W p : Nat) :=
  selectPrice m q t W p+extractBound (q+1)+walletBound q (q+1)+5

theorem inspect_steps (S : Labeling (Fin t) m q B) (i : Fin B) (v : Trace m)
    (fast : D.Within p) (len : v.log.length ≤ q+1) (views : ViewBound v.log (q+1)) :
    (inspect D k S.train i v).steps ≤ inspectPrice m q t W p := by
  simp only [inspect,extract_value]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (select_steps D S i v fast len views) (extract_steps len))
    (wallet_steps _ _ _ (fits len views))) 5

variable (Y : Fin t → Trace m) (L : Vector (Fin B) t)

def labels (L : Vector (Fin B) t) : Fin t → Fin B := fun i ↦ L[i.val]

theorem labels_eq : L = Vector.ofFn (labels L) := by
  ext j h
  rw [Vector.getElem_ofFn]
  rfl

def check : Tick Bool :=
  let cache := train D Y L
  let ok := testAll t fun i ↦ inspect D k cache.value (labels L i) (Y i)
  ⟨ok.value,cache.steps+ok.steps+3⟩

theorem check_value : (check D k Y L).value =
    (F.data Y (labels L) (Common.all m)).check k := by
  simp only [check,train_value D Y L (labels_eq L),testAll_value,inspect_value,Labeling.check]
  rfl

theorem check_eq (f : Fin t → Fin B) :
    (check D k Y (Vector.ofFn f)).value = (F.data Y f (Common.all m)).check k := by
  have eq : labels (Vector.ofFn f) = f := by
    funext i
    simp [labels]
  rw [check_value,eq]

theorem check_iff : (check D k Y L).value = true ↔
    ∃ T, (F.data Y (labels L) (Common.all m)).Covers T k := by
  rw [check_value,Labeling.check_iff,Labeling.clear_iff]

def checkPrice (m q t B W p : Nat) :=
  trainCost m q t B W p+testBound t (inspectPrice m q t W p)+3

theorem check_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (check D k Y L).steps ≤ checkPrice m q t B W p := by
  simp only [check,train_value D Y L (labels_eq L)]
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add (train_steps D Y L fast len)
  exact testAll_steps fun i ↦ inspect_steps D k _ _ _ fast (len i).1 (len i).2

theorem check_poly {m q t B W p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ checkPrice (m z) (q z) (t z) (B z) (W z) (p z)) :=
  let rows := pq.add (PolyBound.const 1)
  let users := pm.add (PolyBound.const 1)
  let four := PolyBound.const 4
  let each := (((Slicer.price_poly pq).add pp).add (read_poly pt pW)).add four
  let mask := ((fill_poly rows each).add (fill_poly users four)).add (PolyBound.const 3)
  let ask := ((mask.add (extract_poly rows)).add (wallet_poly pq rows)).add (PolyBound.const 5)
  ((train_poly pm pq pt pB pW pp).add (test_poly pt ask)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
