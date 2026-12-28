module

public import Proofs.BeeKEM.Security.SelectLevelsBiasFit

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

variable (v : CoveringArray.Row (Coord m q)) (R : Nat) (i : Slot q) (t : Transcript (User m))

def changed (c : Coord m q) : Tick (Option (Coord m q)) :=
  ⟨if v c then some c else none,4⟩

def budget : Tick Bool :=
  let xs := inspect i t.log
  let ys := collect (changed v) xs.value
  let c := tally ys.value
  ⟨decide (c.value ≤ R),xs.steps + ys.steps + c.steps + 2⟩

theorem budget_value : (budget v R i t).value = decide ((used i t v).card ≤ R) := by
  have eq : (collect (changed v) (inspect i t.log).value).value.toFinset = used i t v := by
    ext a
    simp only [collect_value,inspect_value,changed,used,Cover.touched,Finset.mem_filter,
      List.mem_toFinset,List.mem_filterMap]
    constructor
    · rintro ⟨c,hit,eq⟩
      split at eq
      · obtain rfl := Option.some.inj eq
        exact ⟨hit,by assumption⟩
      contradiction
    rintro ⟨hit,yes⟩
    exact ⟨a,hit,ite_eq_left yes⟩
  simp only [budget,tally,Lottery.Audit.distinct_value,eq]

def budgetBound (N : Nat) := scanBound N 10 + scanBound N 4 + tallyBound N + 2

theorem budget_steps {N : Nat} (len : t.log.length ≤ N) :
    (budget v R i t).steps ≤ budgetBound N := by
  have read : (inspect i t.log).value.length ≤ N := by
    rw [inspect_value]
    exact (List.length_filterMap_le _ _).trans len
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (inspect_steps i t.log len)
    (collect_steps (f := changed v) (p := 4) read fun _ _ ↦ le_rfl)) (tally_steps _ ((collect_length (changed v) _).trans read))) 2

theorem budget_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ budgetBound (N z)) :=
  (((scan_poly pn (PolyBound.const 10)).add (scan_poly pn (PolyBound.const 4))).add
    (tally_poly pn)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
