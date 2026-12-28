module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckStage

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

variable {a : Option (Slot q)} {b : Fin 3}

def Missing (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View)
    (a : Option (Slot q)) :=
  ∃ e, Query.update x e ∈ t.log ∧ e ∈ t.dag.atEvent (i.val+1) ∧ e ∉ s ∧
    ∀ j : Slot q, a = some j → j.val+1 ∈ t.dag.past e

def Cause (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m)
    (s : View) (a : Option (Slot q)) (b : Fin 3) :=
  (b = 0 ∧ a = none ∧ Turns.blind hh i t x s) ∨
  (b = 1 ∧ Missing i t x s a ∧ visible t s ∧ counter t.log s x < atSlot t i x ∧
    ∀ j, a = some j → Turns.held hh k i t x s j ∧ ¬ Timing.Asked t.log (j.val+1)) ∨
  (b = 2 ∧ a = none ∧ Turns.rejoined hh k i t x s)

variable (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise x s ∈ t.log)
include log hit leak

theorem missing (on : linked M t x s a) (low : counter t.log s x < atSlot t i x) :
    Missing i t x s a := by
  have target := log.toActual.event (Nat.succ_pos _) hit.2.2
  have snap := log.toActual.snapshot leak
  have notSub := (log.prefix_iff target snap).not.mpr low.not_ge
  obtain ⟨e,mem,out⟩ := Finset.not_subset.mp notSub
  obtain ⟨seen,rot⟩ := mem_rotations.mp mem
  have miss : e ∉ s := fun yes ↦ out (mem_rotations.mpr ⟨yes,rot⟩)
  refine ⟨e,rot,seen,miss,?_⟩
  rintro j rfl
  obtain ⟨_,old,up⟩ := on
  have le := (log.ordered x _ _ (Nat.succ_pos _) (target.pos _ seen) up rot).resolve_right
    (fun before ↦ miss (t.dag.event_subset snap.closed old before))
  exact (Finset.mem_insert.mp le).resolve_left (fun eq ↦ miss (eq ▸ old))

theorem cause (pos : 0 < k) (bad : clash (required hh i t) t k x s a)
    (ok : allowed a b = true) (status : Step k i t x s b) :
    Cause hh k i t x s a b := by
  rcases status with ⟨rfl,dark⟩|⟨rfl,on,low⟩|⟨rfl,high⟩
  · have eq : a = none := by
      cases a with
      | none => rfl
      | some _ => exact (show False from (by decide : ¬ (0 : Fin 3) = 1) (of_decide_eq_true ok)).elim
    subst a
    exact .inl ⟨rfl,rfl,dark,bad.1⟩
  · refine .inr (.inl ⟨rfl,missing log hit leak bad.1 low,on,low,?_⟩)
    rintro j rfl
    have held := (held_iff log leak).mp bad
    exact ⟨held,Turns.held_unasked log hit leak held⟩
  · have eq : a = none := by
      cases a with
      | none => rfl
      | some _ => exact (show False from (by decide : ¬ (2 : Fin 3) = 1) (of_decide_eq_true ok)).elim
    subst a
    have ini := init_iff.mp bad
    have adv := (Turns.advanced log hit pos leak).mpr high
    have lt := Nat.lt_of_add_lt_add_right (high.trans_lt ini.2)
    refine .inr (.inr ⟨rfl,rfl,high,lt,fun before ↦ ?_,ini⟩)
    have w := (Lineage.witness_iff hit.2.1).mpr adv
    have le := w.leaf_count log.toActual hit.1.1 leak before
    rw [← Scan.later_eq] at le
    exact (Turns.initial_iff.mpr ini.2).not_ge le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.AncestorCheck
