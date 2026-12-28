module

public import Proofs.BeeKEM.Security.PhaseCostClosureTrain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter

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
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Teach.Meter (Code Codes Fast compareCost)
open Pack (Labeling Feature)
open Pack.Labeling (Cells Cache sameLog)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)
open Select.Meter.Log (records extract extract_value extract_steps extractBound extract_poly
  needsLeaf_steps leafBound fits)
open Lottery.Audit (edge edge_value edge_steps edgeBound leaf leaf_value report_steps reportBound
  report_poly)
open Compile (unrestricted AccessCode)

variable {m q B W t p : Nat} {C : Plan m q B W} {F : Feature m q W}

def cut (D : Feature.Program F) (s : Wide.Slot q) (xs : List (Query (User m))) :
    Tick (List (Query (User m))) :=
  let prefixLog := Slicer.through.take s xs
  let w := D.run s prefixLog.value
  ⟨Feature.key m w.value,prefixLog.steps+w.steps+Nat.clog 2 W+4⟩

theorem cut_value (D : Feature.Program F) (s : Wide.Slot q) (xs : List (Query (User m))) :
    (cut D s xs).value = F.cut s xs := by
  simp only [cut,Slicer.value,D.value,Feature.cut]

theorem cut_steps {D : Feature.Program F} (fast : D.Within p)
    (s : Wide.Slot q) (xs : List (Query (User m))) (len : xs.length ≤ q+1)
    (views : ViewBound xs (q+1)) :
    (cut D s xs).steps ≤ Slicer.price q+p+Nat.clog 2 W+4 := by
  obtain ⟨l,v⟩ := Slicer.through.limits s xs len views
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Slicer.through_within s xs len views) (fast s _ l v)) _) _

variable (U : Code C)

def precompute (v : Trace m) : Tick (RowData m q B W) :=
  let r := extract v.log
  let group := U.group v
  let tags := U.tags v
  let wanted := Cost.Path.table fun i : Wide.Slot q ↦
    let ask := someOf v.log ((unrestricted m).address i)
    let up := someOf v.log fun x ↦ ⟨Screen.updateAt (i.val+1) x,3⟩
    ⟨ask.value && up.value,ask.steps+up.steps+2⟩
  let rows := Cost.Path.table fun j : Wide.Slot q ↦
    Cost.Path.table (edge v.dag r.value v.log j)
  let users := Cost.Path.table fun j : Wide.Slot q ↦
    Cost.Path.table (leaf v.dag r.value v.log j)
  ⟨⟨group.value,tags.value,wanted.value,rows.value,users.value⟩,
    r.steps+group.steps+tags.steps+wanted.steps+rows.steps+users.steps+8⟩

def index (Y : Fin t → Trace m) : Tick (Store m q B W t) :=
  Cost.Path.table fun i ↦ precompute U (Y i)

theorem represents (Y : Fin t → Trace m) : Represents (index U Y).value (data C Y) := by
  constructor <;> intros <;>
    simp only [index,table_value,precompute,U.group_value,U.tags_value,Teach.Meter.snapshot,
      some_value,AccessCode.address_value,extract_value,edge_value,leaf_value] <;> rfl

def prePrice (m q p : Nat) :=
  extractBound (q+1) + p + Code.tagCost q p +
  fillBound (q+1) (scanBound (q+1) (1+5)+scanBound (q+1) 3+2) +
  fillBound (q+1) (fillBound (q+1) (edgeBound m q (q+1))) +
  fillBound (q+1) (fillBound (m+1) (leafBound m (q+1)+reportBound (q+1) q+4)) + 8

theorem precompute_steps (fast : U.Within p) (v : Trace m) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) : (precompute U v).steps ≤ prePrice m q p := by
  simp only [precompute,extract_value]
  have ok := fits len views
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.add_le_add (Nat.add_le_add (extract_steps len) (fast.group v len views))
          (U.tags_steps fast v len views)
      apply table_steps
      intro i
      apply Nat.add_le_add_right _ 2
      exact Nat.add_le_add (someOf_steps len fun x _ ↦
        (unrestricted m).address_steps i AccessCode.unrestricted_within x)
        (someOf_steps len fun _ _ ↦ le_rfl)
    exact table_steps fun j ↦ table_steps fun s ↦ edge_steps _ _ _ j s len ok
  apply table_steps
  intro j
  apply table_steps
  intro u
  exact Nat.add_le_add_right (Nat.add_le_add (needsLeaf_steps _ _ _ j u len ok)
    (report_steps _ _ u j len)) 4

def indexPrice (m q t p : Nat) := fillBound t (prePrice m q p)

theorem index_steps (fast : U.Within p) {Y : Fin t → Trace m}
    (len : TraceCode.Sized q Y) : (index U Y).steps ≤ indexPrice m q t p :=
  table_steps fun i ↦ precompute_steps U fast _ (len i).1 (len i).2

theorem index_poly {m q t p : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) (pp : PolyBound p) :
    PolyBound (fun z ↦ indexPrice (m z) (q z) (t z) (p z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let four := PolyBound.const 4
  let users := pm.add one
  let rows := pq.add one
  let tags := fill_poly rows (((Slicer.price_poly pq).add pp).add two)
  let updates := scan_poly rows three
  let older := scan_poly rows (PolyBound.const 6)
  let wanted := fill_poly rows (((scan_poly rows (PolyBound.const (1+5))).add updates).add two)
  let report := report_poly rows pq
  let pair := ((updates.add (older.add three)).add report).add (PolyBound.const 16)
  let row := test_poly users ((updates.add (test_poly users pair)).add two)
  let graph := fill_poly rows (fill_poly rows row)
  let entered := ((scan_poly rows four).add (scan_poly rows (PolyBound.const 5))).add one
  let refresh := scan_poly rows (older.add (PolyBound.const 7))
  let orig := ((entered.add refresh).add (test_poly users (updates.add (PolyBound.const 8)))).add three
  let base := fill_poly rows (fill_poly users ((orig.add report).add four))
  let head := ((extract_poly rows).add pp).add tags
  fill_poly pt ((((head.add wanted).add graph).add base).add (PolyBound.const 8))

def train (Y : Fin t → Trace m) : Tick (Cache m q B) :=
  let input := index U Y
  let cache := compile input.value
  ⟨cache.value,input.steps+cache.steps+3⟩

theorem train_value (Y : Fin t → Trace m) :
    (train U Y).value = (data C Y).train :=
  compile_value _ (represents U Y)

theorem train_steps (fast : U.Within p) {Y : Fin t → Trace m} (len : TraceCode.Sized q Y) :
    (train U Y).steps ≤ indexPrice m q t p+price m q t B W+3 :=
  Nat.add_le_add_right (Nat.add_le_add (index_steps U fast len) (compile_steps _)) 3

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
