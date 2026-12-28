module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkReason

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_steps first_value)
open Wide.Select.Meter.Log (Tables records Fits extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)

variable {N : Nat} {R : Tables m}

abbrev Token (m q : Nat) := Slot q × User m × Fin (q+2) × Fin 4

def width (m q : Nat) := (q+1) * ((m+1) * ((q+2)*4))

def encode (m q : Nat) : Token m q ≃ Fin (width m q) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  (pq.add (PolyBound.const 1)).mul ((pm.add (PolyBound.const 1)).mul
    ((pq.add (PolyBound.const 2)).mul (PolyBound.const 4)))

def pack (R : Tables m) (g : DAG) (k : Nat) (i : Slot q) (a : Entry m) :
    Tick (Token m q) :=
  let num := count R i a
  let tag := kind R g k i a.1.1 a.1.2
  ⟨(⟨min a.2 q,Nat.lt_succ_of_le (min_le_right ..)⟩,a.1.1,
      ⟨min num.value (q+1),Nat.lt_succ_of_le (min_le_right ..)⟩,tag.value),
    num.steps+tag.steps+10⟩

def read (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Token m q) :=
  let res := find k i t
  match res.value with
  | none => ⟨(0,0,0,0),res.steps+5⟩
  | some a =>
    let r := extract t.log
    let out := pack r.value t.dag k i a
    ⟨out.value,res.steps+r.steps+out.steps+2⟩

theorem read_value {a : Entry m} (yes : (find k i t).value = some a) :
    (read k i t).value = (pack (records t.log) t.dag k i a).value := by
  simp only [read,yes,extract_value]

def Report (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : Token m q) : Prop :=
  ∃ s, (Scan.leaks t.log)[b.1.val]? = some (b.2.1,s) ∧
    later t.log s b.2.1 (cut t i b.2.1 s) = b.2.2.1.val ∧ b.2.2.1.val < k ∧
      Reason k i t b.2.1 s b.2.2.2

theorem report (log : EntryLog t.dag t.log) (len : t.log.length ≤ q+1)
    (bad : short k i t) : Report k i t (read k i t).value := by
  cases yes : (find k i t).value with
  | none => exact (bad.2 (none_iff.mp yes)).elim
  | some a =>
    obtain ⟨get,low⟩ := found yes
    have bound := (show (Scan.leaks t.log).length ≤ q+1 from
      (List.length_filterMap_le _ _).trans len)
    have small : a.2 ≤ q := Nat.le_of_lt_succ
      ((List.getElem?_eq_some_iff.mp get).choose.trans_le bound)
    have ok := reason log bad.1 (member yes) low
    have cap : later t.log a.1.2 a.1.1 (cut t i a.1.1 a.1.2) ≤ q+1 :=
      Scan.later_le.trans (Scan.issuedAfter_bound.trans len)
    rw [read_value yes]
    simp only [pack,count_value,min_eq_left small,min_eq_left cap,Report]
    exact ⟨a.1.2,get,rfl,low,ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
