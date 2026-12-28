module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixSize

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

open Common.Pack.Labeling.Cache (views views_iff views_steps pairing pairing_iff pairing_steps
  query query_iff query_steps pairPrice pairPrice_poly queryPrice)

variable {v w : Word m a} {ws : List (Word m a)}

def test (v w : Word m a) : Tick Bool :=
  (pairing query v.1 w.1).both <| Cost.every (List.finRange (a+1)) fun z ↦
    let e := views (v.2 z) (w.2 z)
    ⟨e.value,e.steps+4⟩

theorem test_iff (v w : Word m a) : (test v w).value = true ↔ v = w := by
  simp only [test,Tick.both_true,pairing_iff query_iff,Cost.every_true,List.mem_finRange,
    true_implies,views_iff]
  exact ⟨fun h ↦ Prod.ext h.1 (funext h.2),by rintro rfl; exact ⟨rfl,fun _ ↦ rfl⟩⟩

def testFee (q : Nat) :=
  pairPrice (q+1) (queryPrice (q+1)) + Cost.scanBound (q+2) (pairPrice (q+1) 1 + 4) + 1

theorem test_steps (le : a ≤ q+1) (ok : Fits q v) (w : Word m a) :
    (test v w).steps ≤ testFee q := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (pairing_steps _ ok.short (query_steps ok.limit))
  apply Cost.every_steps (List.length_finRange.trans_le (Nat.succ_le_succ le))
  intro z _
  exact Nat.add_le_add_right (views_steps _ (ok.graph z)) 4

theorem test_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound fun z ↦ testFee (q z) :=
  let size := pq.add (PolyBound.const 1)
  let one := pairPrice_poly size (PolyBound.const 1)
  let log := pairPrice_poly size (one.add (PolyBound.const 12))
  let dag := Cost.scan_poly (pq.add (PolyBound.const 2)) (one.add (PolyBound.const 4))
  (log.add dag).add (PolyBound.const 1)

def lookup (t : Transcript (User m)) (ws : List (Word m a)) : Tick Bool :=
  let xs := cut a t.log
  let v : Word m a := (xs.value, fun z ↦ t.dag.past z.val)
  let found := Cost.someOf ws (test v)
  ⟨found.value,xs.steps+found.steps+4⟩

theorem lookup_iff : (lookup t ws).value = true ↔ word a t ∈ ws := by
  simp only [lookup,cut_value,Cost.someOf_true,test_iff,word]
  exact ⟨fun ⟨_,mem,eq⟩ ↦ eq.symm ▸ mem,fun mem ↦ ⟨_,mem,rfl⟩⟩

def lookupFee (q L : Nat) := (q+1)*8+1 + Cost.scanBound L (testFee q) + 4

theorem lookup_steps (le : a ≤ q+1) (few : ws.length ≤ L) (len : t.log.length ≤ q+1)
    (lim : ViewBound t.log (q+1)) : (lookup t ws).steps ≤ lookupFee q L := by
  simp only [lookup,cut_value]
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (cut_steps len)
    (Cost.someOf_steps few (fun w _ ↦ test_steps le (fits le len lim) w))

theorem lookup_poly {q L : Nat → Nat} (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound fun z ↦ lookupFee (q z) (L z) :=
  let one := PolyBound.const 1
  let log := ((pq.add one).mul (PolyBound.const 8)).add one
  (log.add (Cost.scan_poly pl (test_poly pq))).add (PolyBound.const 4)

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
