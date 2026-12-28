module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkCost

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

def sees (R : Tables m) (s : View) : Tick Bool :=
  Cost.someOf R.updates (fun y ↦ ⟨decide (y.2 ∈ s),2⟩)

def complete (R : Tables m) (g : DAG) (i : Slot q) (x : User m) (s : View) : Tick Bool :=
  Cost.every R.updates (fun y ↦
    ⟨decide (y.1 = x → y.2 ∈ g.atEvent (i.val+1) → y.2 ∈ s),7⟩)

def kind (R : Tables m) (g : DAG) (k : Nat) (i : Slot q) (x : User m) (s : View) :
    Tick (Fin 4) :=
  let on := sees R s
  let all := complete R g i x s
  let tail := Meter.Log.later R s x (i.val+1)
  ⟨if on.value then
     if all.value then if tail.value < k then 2 else 3
     else 1
   else 0, on.steps+all.steps+tail.steps+5⟩

theorem sees_iff : (sees (records t.log) s).value = true ↔ visible t s := by
  simp only [sees,records,Cost.someOf_true,Prod.exists,Scan.mem_updates,decide_eq_true_eq]
  exact ⟨fun ⟨b,e,up,seen⟩ ↦ ⟨e,seen,b,up⟩,fun ⟨e,seen,b,up⟩ ↦ ⟨b,e,up,seen⟩⟩

theorem complete_iff (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (leak : Query.compromise x s ∈ t.log) :
    (complete (records t.log) t.dag i x s).value = true ↔ atSlot t i x ≤ counter t.log s x := by
  rw [atSlot,← log.prefix_iff (log.toActual.event (Nat.succ_pos _) up) (log.toActual.snapshot leak)]
  simp only [complete,records,Cost.every_true,Prod.forall,Scan.mem_updates,decide_eq_true_eq]
  refine ⟨fun ok e mem ↦ ?_,?_⟩
  · obtain ⟨seen,rot⟩ := mem_rotations.mp mem
    exact mem_rotations.mpr ⟨ok x e rot rfl seen,rot⟩
  rintro ok _ e rot rfl seen
  exact (mem_rotations.mp (ok (mem_rotations.mpr ⟨seen,rot⟩))).1

def kindFee (N : Nat) := scanBound N 2 + scanBound N 7 + laterBound N + 5

theorem kind_steps (ok : Meter.Log.Fits R N) (g : DAG) (k : Nat) (i : Slot q) (x : User m)
    (s : View) (small : s.card ≤ N) : (kind R g k i x s).steps ≤ kindFee N := by
  unfold kind sees complete kindFee
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ ?_)
    (later_steps R s x (i.val+1) ok small)) 5
  · apply Cost.someOf_steps ok.updates
    exact fun _ _ ↦ le_rfl
  apply Cost.every_steps ok.updates
  exact fun _ _ ↦ le_rfl

theorem kind_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ kindFee (N z)) :=
  (((scan_poly pn (PolyBound.const 2)).add (scan_poly pn (PolyBound.const 7))).add
    (later_poly pn)).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
