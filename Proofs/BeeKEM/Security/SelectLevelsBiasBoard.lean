module

public import Proofs.BeeKEM.Security.SelectLevelsBiasFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord value delta distance mem_delta radix)
open CoveringArray (Agrees)
open Cover (touched)
open Wallet

open Cost (Tick ViewBound collect collect_value collect_steps collect_length scanBound scan_poly)
open Lottery.Audit (inspect inspect_value inspect_steps tally tally_steps tallyBound tally_poly
  walletRule walletRule_steps walletRule_value ruleBound rule_poly)
open Select.Meter (first first_value first_steps Classifier)
open Meter.Log (extract extract_value extract_steps extractBound extract_poly)

structure Board (m q L : Nat) where
  mask : Slot q → Fin L → Mask m q
  changes : Fin L → CoveringArray.Row (Coord m q)
  active : ∀ i r, (mask i r).row i = true

namespace Board

variable {L : Nat} (C : Board m q L) (R k : Nat) (i : Slot q) (t : Transcript (User m))

def Good (a : Fin L) : Prop :=
  (used i t (C.changes a)).card ≤ R ∧ Lottery.Pins.Valid t.dag t.log k (C.mask i a)

def test (a : Fin L) : Tick Bool :=
  let data := extract t.log
  let ok := (budget (C.changes a) R i t).both
    (walletRule (C.mask i a) t.dag data.value t.log k)
  ⟨ok.value,data.steps + ok.steps + 4⟩

theorem test_iff (a : Fin L) : (C.test R k i t a).value = true ↔ C.Good R k i t a := by
  simp only [test,Tick.both,extract_value,budget_value,walletRule_value _ _ _ k i,
    Bool.and_eq_true,decide_eq_true_eq,Scan.walletRule_iff,Good,Lottery.Pins.Valid]

def search : Tick (Option (Fin L)) :=
  let run := Select.Meter.first (C.test R k i t) (List.finRange L)
  ⟨run.value,run.steps + 4*L + 2⟩

theorem search_value : (C.search R k i t).value =
    (List.finRange L).find? (fun a ↦ (C.test R k i t a).value) :=
  first_value _ _

theorem found {a : Fin L} (hit : (C.search R k i t).value = some a) :
    C.Good R k i t a := by
  rw [search_value] at hit
  have h := List.find?_some hit
  exact (C.test_iff R k i t a).mp h

theorem search_iff : (C.search R k i t).value.isSome = true ↔ ∃ a, C.Good R k i t a := by
  simp only [search_value,List.find?_isSome,List.mem_finRange,true_and,test_iff]

def testBound (m q : Nat) :=
  extractBound (q+1) + (budgetBound (q+1) + ruleBound m q (q+1) + 1) + 4

def searchBound (m q L : Nat) :=
  scanBound L (testBound m q) + 4*L + 2

theorem test_steps (a : Fin L) (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (C.test R k i t a).steps ≤ testBound m q := by
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact Nat.add_le_add_right (Nat.add_le_add (extract_steps len)
    (Nat.add_le_add_right (Nat.add_le_add (budget_steps _ R i t len)
      (walletRule_steps (C.mask i a) t.dag _ t.log k len fit)) 1)) 4

theorem search_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (C.search R k i t).steps ≤ searchBound m q L := by
  unfold search searchBound
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (first_steps List.length_finRange.le (fun a _ ↦ C.test_steps R k i t a len views)) _) _

theorem search_poly {m q L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ searchBound (m z) (q z) (L z)) :=
  let n := pq.add (PolyBound.const 1)
  let fees := ((budget_poly n).add (rule_poly pm pq n)).add (PolyBound.const 1)
  let check := ((extract_poly n).add fees).add (PolyBound.const 4)
  ((scan_poly pl check).add ((PolyBound.const 4).mul pl)).add (PolyBound.const 2)

end Board

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
