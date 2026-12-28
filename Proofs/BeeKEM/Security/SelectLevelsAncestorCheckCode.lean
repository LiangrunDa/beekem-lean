module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckLocate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck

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

abbrev Token (m q : Nat) := Option (Slot q) × Slot q × User m × Fin (q+2) × Fin 3

def width (m q : Nat) := (q+2) * ((q+1) * ((m+1) * ((q+2)*3)))

def encode (m q : Nat) : Token m q ≃ Fin (width m q) :=
  (Equiv.prodCongr (finSuccEquiv (q+1)).symm ((Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv)).trans finProdFinEquiv

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  let len := pq.add (PolyBound.const 2)
  len.mul ((pq.add (PolyBound.const 1)).mul ((pm.add (PolyBound.const 1)).mul
    (len.mul (PolyBound.const 3))))

def pack (R : Tables m) (g : DAG) (i : Slot q) (a : Candidate m q) : Tick (Token m q) :=
  let x := a.1.1.1
  let s := a.1.1.2
  let num := measureAge R x s a.2
  let b := stage R g i x s
  ⟨(a.2,⟨min a.1.2 q,Nat.lt_succ_of_le (min_le_right ..)⟩,x,
      ⟨min num.value (q+1),Nat.lt_succ_of_le (min_le_right ..)⟩,b.value),
    num.steps+b.steps+12⟩

def read (h k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Token m q) :=
  let res := locate h k i t
  match res.value with
  | none => ⟨(none,0,0,0,0),res.steps+6⟩
  | some a =>
    let r := extract t.log
    let out := pack r.value t.dag i a
    ⟨out.value,res.steps+r.steps+out.steps+2⟩

theorem read_value {a : Candidate m q} (yes : (locate h k i t).value = some a) :
    (read h k i t).value = (pack (records t.log) t.dag i a).value := by
  simp only [read,yes,extract_value]

def Report (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : Token m q) :=
  Feasible h i t ∧ ∃ s, (Scan.leaks t.log)[b.2.1.val]? = some (b.2.2.1,s) ∧
    clash (required hh i t) t k b.2.2.1 s b.1 ∧ age t b.2.2.1 s b.1 = b.2.2.2.1.val ∧
    Cause hh k i t b.2.2.1 s b.1 b.2.2.2.2

theorem report (hh : 0 < h) (pos : 0 < k) (log : EntryLog t.dag t.log)
    (len : t.log.length ≤ q+1) (good : EndFilter.scored (audit h k i) k t) :
    Screen.Accept k i.val t ∧ Report hh k i t (read h k i t).value := by
  obtain ⟨hit,bad⟩ := audit_value.mp good
  cases yes : (locate h k i t).value with
  | none => exact (bad yes).elim
  | some a =>
    obtain ⟨ready,ok⟩ := locate_found hh yes
    have bound := (show (Scan.leaks t.log).length ≤ q+1 from
      (List.length_filterMap_le _ _).trans len)
    have small : a.1.2 ≤ q := Nat.le_of_lt_succ
      ((List.getElem?_eq_some_iff.mp ok.1).choose.trans_le bound)
    have why := cause log hit ok.leak pos ok.2.1 ok.2.2 (stage_step log hit ok.leak)
    have cap := (age_le t a.1.1.1 a.1.1.2 a.2).trans len
    rw [read_value yes]
    simp only [pack,measureAge_value,min_eq_left small,min_eq_left cap,Report]
    exact ⟨hit,ready,a.1.1.2,ok.1,ok.2.1,rfl,why⟩

theorem Report.denied {b : Token m q} (good : Report hh k i t b)
    (hit : Screen.Accept k i.val t) : Replay.Mixed.Denied q h k i t := by
  obtain ⟨_,s,get,bad,_⟩ := good
  have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩)
  refine ⟨hit,lt_of_le_of_ne (Evidence.optimal_le _ _) fun eq ↦ ?_⟩
  exact outside_iff.mp ((TracePlan.full_iff hh).mp eq).2 _ _ leak _ bad

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
