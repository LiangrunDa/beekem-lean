module

public import Proofs.BeeKEM.Security.SelectLevelsWalletGapOff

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

open PrefixClock (parallel surplus)
open Scan (later lastAdd)

def Effect (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View)
    (u : Option (Slot q)) (b : Fin 3) :=
  (b = 0 ∧ u = none ∧ ¬ visible t s) ∨
  (b = 1 ∧ visible t s ∧ counter t.log s x < atSlot t i x ∧
    AncestorCheck.Missing i t x s u) ∨
  (b = 2 ∧ atSlot t i x + k ≤ counter t.log s x ∧
    ((u = none ∧ atSlot t i x < Turns.restart t s x ∧
        ¬ Timing.JoinsBefore t.dag t.log (i.val+1) s x) ∨
      ∃ j, u = some j ∧ j.val+1 ∈ parallel t i x s ∧ i.val+1 ∉ s ∧
        surplus t k i x s < (parallel t i x s).card))

variable (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise x s ∈ t.log)
include log hit leak

theorem parallel_row (bad : clash (Profile.through m h i) t k x s (some j))
    (high : atSlot t i x+k ≤ counter t.log s x) :
    j.val+1 ∈ parallel t i x s ∧ i.val+1 ∉ s ∧
      surplus t k i x s < (parallel t i x s).card := by
  obtain ⟨⟨on,seen,up⟩,few⟩ := bad
  have le : j ≤ i := Profile.through_le (of_decide_eq_true on)
  have lt := ((Turns.row_iff log leak up).mp ⟨seen,few⟩).2
  have missing : j.val+1 ∉ t.dag.atEvent (i.val+1) := by
    intro mem
    have before : atSlot t j x ≤ atSlot t i x :=
      Timing.counter_mono (t.dag.event_subset (t.dag.event_closed _) mem)
    exact lt.not_ge (((Nat.add_le_add_right before k).trans high).trans (Nat.le_add_right ..))
  have early := Nat.succ_le_succ (show j.val ≤ i.val from le)
  have low : later t.log s x (i.val+1) < k :=
    (PrefixClock.later_anti early).trans_lt (Scan.later_le.trans_lt few)
  have absent := fun yes ↦ low.not_ge (PrefixClock.seen_later log hit leak yes)
  have ne : i.val+1 ≠ j.val+1 := fun eq ↦ absent (eq.symm ▸ seen)
  refine ⟨PrefixClock.mem_parallel.mpr ⟨seen,up,lt_of_le_of_ne early ne.symm,
    ne,fun mem ↦ early.not_gt (t.dag.ranked mem),
    fun mem ↦ missing (Finset.mem_insert_of_mem mem)⟩,absent,?_⟩
  have ready : atSlot t i x ≤ counter t.log s x := (Nat.le_add_right _ _).trans high
  have eq := PrefixClock.parallel_eq log hit.2.2 leak ready
  unfold surplus
  omega

theorem effect (pos : 0 < k) (bad : clash (Profile.through m h i) t k x s u)
    (status : AncestorCheck.Step k i t x s b) : Effect k i t x s u b := by
  rcases status with ⟨rfl,dark⟩|⟨rfl,on,low⟩|⟨rfl,high⟩
  · refine .inl ⟨rfl,?_,dark⟩
    cases u with
    | none => rfl
    | some j =>
      obtain ⟨_,seen,up⟩ := bad.1
      exact (dark ⟨_,seen,x,up⟩).elim
  · exact .inr (.inl ⟨rfl,on,low,AncestorCheck.missing log hit leak bad.1 low⟩)
  refine .inr (.inr ⟨rfl,high,?_⟩)
  cases u with
  | some j => exact .inr ⟨j,rfl,parallel_row log hit leak bad high⟩
  | none =>
    have few : later t.log s x (lastAdd t.log s x) < k := bad.2
    have lt := Nat.lt_of_add_lt_add_right (high.trans_lt (Turns.initial_iff.mp few))
    refine .inl ⟨rfl,lt,fun before ↦ ?_⟩
    have adv := (Turns.advanced log hit pos leak).mpr high
    have w := (Lineage.witness_iff hit.2.1).mpr adv
    have le := w.leaf_count log.toActual hit.1.1 leak before
    rw [← Scan.later_eq] at le
    exact few.not_ge le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap
