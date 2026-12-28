module

public import Proofs.BeeKEM.Security.PhaseTrafficClockCounter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

open ScanRows.Intervals.Breaks (Stayed)
open ScanRows.Intervals.Breaks.Presence (replay_live remove_event)

def tagOf : Option Nat → OriginTag
  | none => none
  | some n => some (if n = 0 then none else some n)

def received (t : Trace m) (d : Nat) (y : User m) : Option Nat :=
  if Roster.active t.dag t.log d y then some (Timing.counter t.log (t.dag.past d) y)
  else none

theorem by_count (ok : Truth t) (up : Query.update x (i.val+1) ∈ t.log) (other : y ≠ x)
    (order : Roster.active t.dag t.log (i.val+1) y = true →
      Timing.InOrder t.log (t.dag.past (i.val+1)) y) :
    localSource q t (i.val+1) y = tagOf (received t (i.val+1) y) := by
  unfold received
  split
  · rename_i live
    exact count_source ok up other live (order live)
  rename_i notHere
  simp only [Roster.active,Option.isSome_iff_ne_none,not_not] at notHere
  simp only [localSource,Roster.source,notHere,Option.map_none,tagOf]

abbrev Schedule (m : Nat) := Key m → User m → Option Nat

def diagram (C : Schedule m) : Sketch m := fun _ a y ↦ tagOf (C a y)

def Scheduled (C : Schedule m) (q : Nat) (t : Trace m) : Prop :=
  ∀ j : Wide.Slot q, ∀ x, Query.update x (j.val+1) ∈ t.log → ∀ y, y ≠ x →
    (Roster.active t.dag t.log (j.val+1) y = true →
      Timing.InOrder t.log (t.dag.past (j.val+1)) y) ∧
    received t (j.val+1) y = C (key t.log x j) y

theorem Scheduled.fits {C : Schedule m} (order : Scheduled C q t) (ok : Truth t) :
    Fits (diagram C) q t := by
  intro _ _ _ _ j _ x up y other
  obtain ⟨early,eq⟩ := order j x up y other
  exact (by_count ok up other early).trans (congrArg tagOf eq)

def rounds (m : Nat) : Schedule m := fun a _ ↦ some (a.2 - 1)

def Admitted (t : Trace m) (d : Nat) (x : User m) :=
  Roster.creator t.dag t.log d = some x ∨
    ∃ e ∈ t.dag.past d, ∃ a, Roster.eventAt t.log e = some (.add a x)

theorem Admitted.active (h : Admitted t d x) (keep : Stayed t.log (t.dag.past d) x) :
    Roster.active t.dag t.log d x = true := by
  rw [Roster.active,Option.isSome_iff_ne_none,Roster.stamp]
  exact (replay_live (fun e he a eq ↦ keep e he a (remove_event eq))).mpr h

def Barrier (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log → ∀ y, y ≠ x →
    Admitted t (i.val+1) y ∧ Stayed t.log (t.dag.past (i.val+1)) y ∧
      Timing.InOrder t.log (t.dag.past (i.val+1)) y ∧
      Timing.counter t.log (t.dag.past (i.val+1)) y =
        Timing.counter t.log (t.dag.past (i.val+1)) x

theorem Barrier.scheduled (h : Barrier q t) (ok : Truth t) : Scheduled (rounds m) q t := by
  intro i x up y other
  obtain ⟨who,stayed,first,equal⟩ := h i x up y other
  refine ⟨fun _ ↦ first,?_⟩
  simp only [received,who.active stayed,↓reduceIte,rounds,key,next_number ok up,
    Nat.add_sub_cancel,equal]

theorem Barrier.fits (h : Barrier q t) (ok : Truth t) : Fits (diagram (rounds m)) q t :=
  (h.scheduled ok).fits ok

theorem Barrier.covers (h : Barrier q t) (ok : Truth t) :
    Covers (r := r) (fun _ ↦ diagram (rounds m)) q k t :=
  (h.fits ok).covers

def batches (rates : User m → Nat) : Schedule m :=
  fun a y ↦ some (((a.2 - 1) / rates a.1) * rates y)

def Batches (rates : User m → Nat) (q : Nat) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    let n := Timing.counter t.log (t.dag.past (i.val+1)) x
    ∃ complete, complete * rates x ≤ n ∧ n < (complete+1)*rates x ∧
      ∀ y, y ≠ x → Admitted t (i.val+1) y ∧ Stayed t.log (t.dag.past (i.val+1)) y ∧
        Timing.InOrder t.log (t.dag.past (i.val+1)) y ∧
        Timing.counter t.log (t.dag.past (i.val+1)) y = complete * rates y

theorem Batches.scheduled {rates : User m → Nat} (h : Batches rates q t) (ok : Truth t) :
    Scheduled (batches rates) q t := by
  intro i x up y other
  obtain ⟨n,le,lt,others⟩ := h i x up
  obtain ⟨who,stayed,first,count⟩ := others y other
  have pos : 0 < rates x := Nat.pos_of_ne_zero fun bad ↦ by simp [bad] at lt
  have div : Timing.counter t.log (t.dag.past (i.val+1)) x / rates x = n :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr lt))
      ((Nat.le_div_iff_mul_le pos).mpr le)
  refine ⟨fun _ ↦ first,?_⟩
  simp only [received,who.active stayed,↓reduceIte,batches,key,next_number ok up,
    Nat.add_sub_cancel,count,div]

theorem Barrier.batches (h : Barrier q t) : Batches (fun _ ↦ 1) q t := by
  intro i x up n
  refine ⟨n,by simp,by simp,?_⟩
  intro y other
  obtain ⟨who,keep,first,equal⟩ := h i x up y other
  exact ⟨who,keep,first,by simpa only [Nat.mul_one] using equal⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
