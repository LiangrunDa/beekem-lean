module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileLeast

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

def age (t : Transcript (User m)) (x : User m) (s : View) : Option (Slot q) → Nat
  | none => Scan.later t.log s x (Scan.lastAdd t.log s x)
  | some j => Scan.issuedAfter t.log s x (j.val+1)

def linked (M : Profile m q) (t : Transcript (User m)) (x : User m) (s : View) :
    Option (Slot q) → Prop
  | none => M.initial x = true
  | some j => M.leaves.row j = true ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ t.log

def clash (M : Profile m q) (t : Transcript (User m)) (k : Nat) (x : User m)
    (s : View) (a : Option (Slot q)) :=
  linked M t x s a ∧ age t x s a < k

theorem age_le (t : Transcript (User m)) (x : User m) (s : View) (a : Option (Slot q)) :
    age t x s a ≤ t.log.length := by
  cases a with
  | none => exact Scan.later_le.trans Scan.issuedAfter_bound
  | some _ => exact Scan.issuedAfter_bound

theorem outside_iff : M.leaves.OutsideWallet t.log k ↔
    ∀ x s, Query.compromise x s ∈ t.log → ∀ a, ¬ clash M t k x s a := by
  constructor
  · intro ok x s leak a bad
    obtain ⟨init,row⟩ := ok x s leak
    cases a with
    | none => exact bad.2.not_ge (init bad.1)
    | some j => exact bad.2.not_ge (row j bad.1.1 bad.1.2.1 bad.1.2.2)
  intro ok x s leak
  exact ⟨fun on ↦ le_of_not_gt fun lt ↦ ok x s leak none ⟨on,lt⟩,
    fun j on seen rot ↦ le_of_not_gt fun lt ↦ ok x s leak (some j) ⟨⟨on,seen,rot⟩,lt⟩⟩

theorem init_iff :
    clash (required hh i t) t k x s none ↔ Turns.initial hh k i t x s :=
  and_congr_right fun _ ↦ Turns.initial_iff

theorem held_iff (log : EntryLog t.dag t.log) (leak : Query.compromise x s ∈ t.log) :
    clash (required hh i t) t k x s (some j) ↔ Turns.held hh k i t x s j := by
  constructor
  · rintro ⟨⟨on,seen,up⟩,bad⟩
    exact ⟨⟨on,up⟩,(Turns.row_iff log leak up).mp ⟨seen,bad⟩⟩
  rintro ⟨⟨on,up⟩,rest⟩
  obtain ⟨seen,low⟩ := (Turns.row_iff log leak up).mpr rest
  exact ⟨⟨on,seen,up⟩,low⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
