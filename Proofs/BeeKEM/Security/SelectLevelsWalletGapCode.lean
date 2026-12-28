module

public import Proofs.BeeKEM.Security.SelectLevelsWalletGapSearch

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
  measureAge measureAge_value measureAge_steps ageFee age_poly age_le candidates mem_candidates)

variable {u : Option (Slot q)} {b : Fin 3}

def read (h k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Token m q) :=
  let res := search (Profile.through m h i) k t
  let cost := (m+1)+(q+1)*4+res.steps
  match res.value with
  | none => ⟨(none,0,0,0,0),cost+6⟩
  | some a =>
    let r := extract t.log
    let out := AncestorCheck.pack r.value t.dag i a
    ⟨out.value,cost+r.steps+out.steps+2⟩

def Report (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : Token m q) :=
  ∃ s, (Scan.leaks t.log)[b.2.1.val]? = some (b.2.2.1,s) ∧
    Outcome hh k i t b.2.2.1 s b.1 ∧ age t b.2.2.1 s b.1 = b.2.2.2.1.val ∧
    Effect k i t b.2.2.1 s b.1 b.2.2.2.2

theorem report (hh : 0 < h) (pos : 0 < k) (log : EntryLog t.dag t.log)
    (len : t.log.length ≤ q+1) (hit : Screen.Accept k i.val t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (blocked : ¬ (Profile.through m h i).leaves.OutsideWallet t.log k) :
    Report hh k i t (read h k i t).value := by
  cases yes : (search (Profile.through m h i) k t).value with
  | none => exact (blocked (none_iff.mp yes)).elim
  | some a =>
    obtain ⟨get,bad⟩ := found yes
    have bound := (show (Scan.leaks t.log).length ≤ q+1 from
      (List.length_filterMap_le _ _).trans len)
    have small : a.1.2 ≤ q := Nat.le_of_lt_succ
      ((List.getElem?_eq_some_iff.mp get).choose.trans_le bound)
    have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.1.2,get⟩)
    have why := effect log hit leak pos bad (stage_step log hit leak)
    have cap := (age_le t a.1.1.1 a.1.1.2 a.2).trans len
    simp only [read,yes,extract_value,AncestorCheck.pack,measureAge_value,min_eq_left small,min_eq_left cap,Report]
    exact ⟨a.1.1.2,get,outcome hh full leak bad,rfl,why⟩

open AncestorCheck (searchFee search_poly stage_poly)

def fee (m q : Nat) := (m+1)+(q+1)*4+searchFee q (q+1)+extractBound (q+1)+
  (ageFee (q+1)+stageFee (q+1)+12)+6

theorem read_steps (h k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (read h k i t).steps ≤ fee m q := by
  have low := Nat.add_le_add_left (search_steps (Profile.through m h i) k len views)
    ((m+1)+(q+1)*4)
  cases yes : (search (Profile.through m h i) k t).value with
  | none =>
    simp only [read,yes]
    unfold fee
    omega
  | some a =>
    have ok := fits len views
    have mem : a.1.1 ∈ (records t.log).leaks :=
      List.mem_iff_getElem?.mpr ⟨_,(found yes).1⟩
    have paid : (AncestorCheck.pack (records t.log) t.dag i a).steps ≤ ageFee (q+1) + stageFee (q+1) + 12 :=
      Nat.add_le_add_right (Nat.add_le_add (measureAge_steps ok _ (ok.view _ mem) _)
        (AncestorCheck.stage_steps ok _ _ _ _)) _
    simp only [read,yes,extract_value]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add low (extract_steps len)) paid)
      (by decide : 2 ≤ 6)

theorem poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ fee (m z) (q z)) :=
  let one := PolyBound.const 1
  let pn := pq.add one
  let first := ((pm.add one).add (pn.mul (PolyBound.const 4))).add (search_poly pq pn)
  ((first.add (extract_poly pn)).add
    (((age_poly pn).add (stage_poly pn)).add (PolyBound.const 12))).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap
