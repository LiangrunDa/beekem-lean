module

public import Proofs.BeeKEM.Security.SelectLevelsWalletGapEffect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Timing (counter EntryLog)
open Turns (visible atSlot)
open TracePlan (required Feasible)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)
open PrefixClock (Entry)

variable {i j : Slot q} {hh : 0 < h} {k d N : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {M : Profile m q} {R : Tables m}

open AncestorCheck (Candidate Token age clash linked probeFee stage stageFee allowed stage_step
  measureAge measureAge_value measureAge_steps ageFee age_poly pack age_le candidates mem_candidates)

variable {u : Option (Slot q)} {b : Fin 3}

open Wide.Select.Meter (first_steps first_value)
open AncestorCheck (present present_iff amount searchFee search_poly)

def test (R : Tables m) (M : Profile m q) (k : Nat) (a : Candidate m q) : Tick Bool :=
  let on := present R M a.1.1.1 a.1.1.2 a.2
  let num := measureAge R a.1.1.1 a.1.1.2 a.2
  ⟨on.value && decide (num.value < k),on.steps+num.steps+5⟩

theorem test_iff {a : Candidate m q} :
    (test (records t.log) M k a).value = true ↔ clash M t k a.1.1.1 a.1.1.2 a.2 := by
  simp only [test,present_iff,measureAge_value,Bool.and_eq_true,decide_eq_true_eq,clash]

def search (M : Profile m q) (k : Nat) (t : Transcript (User m)) :
    Tick (Option (Candidate m q)) :=
  let r := extract t.log
  let L := candidates r.value q
  let res := Wide.Select.Meter.first (test r.value M k) L
  ⟨res.value,r.steps+r.value.leaks.length*3+(q+2)*3+L.length*4+res.steps+5⟩

theorem search_value (M : Profile m q) (k : Nat) (t : Transcript (User m)) :
    (search M k t).value = (candidates (records t.log) q).find?
      (fun a ↦ (test (records t.log) M k a).value) := by
  simp only [search,extract_value,first_value]

theorem found {a : Candidate m q} (yes : (search M k t).value = some a) :
    (Scan.leaks t.log)[a.1.2]? = some a.1.1 ∧ clash M t k a.1.1.1 a.1.1.2 a.2 := by
  rw [search_value] at yes
  have on := List.find?_some yes
  exact ⟨mem_candidates.mp (List.mem_of_find?_eq_some yes),test_iff.mp on⟩

theorem none_iff : (search M k t).value = none ↔ M.leaves.OutsideWallet t.log k := by
  rw [search_value,List.find?_eq_none,AncestorCheck.outside_iff]
  simp only [mem_candidates,test_iff]
  constructor
  · intro all x s leak u bad
    obtain ⟨r,eq⟩ := List.mem_iff_getElem?.mp (Scan.mem_leaks.mpr leak)
    exact all (((x,s),r),u) eq bad
  intro safe a eq
  exact safe _ _ (Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.1.2,eq⟩)) _

theorem test_steps (ok : Meter.Log.Fits R N) (g : DAG) (M : Profile m q) (k : Nat)
    (i : Slot q) (a : Candidate m q) (mem : a.1.1 ∈ R.leaks) :
    (test R M k a).steps ≤ probeFee N := by
  refine le_trans ?_ (AncestorCheck.probe_steps ok g M k i a mem)
  exact Nat.add_le_add (Nat.le_add_right _ _) (by decide : 5 ≤ 10)

theorem search_steps (M : Profile m q) (k : Nat) (len : t.log.length ≤ N)
    (views : ViewBound t.log N) : (search M k t).steps ≤ searchFee q N := by
  have ok := fits len views
  have size := (amount (records t.log) q).trans_le (Nat.mul_le_mul_right _ ok.leaks)
  simp only [search,extract_value,searchFee]
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (extract_steps len) (Nat.mul_le_mul_right _ ok.leaks)) _)
      (Nat.mul_le_mul_right _ size)
  apply first_steps size
  exact fun a mem ↦ test_steps ok t.dag _ _ 0 a
    (List.mem_iff_getElem?.mpr ⟨_,mem_candidates.mp mem⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap
