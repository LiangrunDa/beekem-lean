module

public import Proofs.BeeKEM.Security.PhaseTrafficClockFamily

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

open Timing (EntryLog Positive)
open Pack (issued)

def numbers (x : User m) (qs : List (Query (User m))) :=
  (qs.filter (issuedBy x)).map issued

theorem mem_numbers : d ∈ numbers x qs ↔ 0 < d ∧ Query.update x d ∈ qs := by
  rw [numbers,List.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨mem,test⟩ := List.mem_filter.mp h
    cases a <;> simp [issuedBy] at test
    obtain ⟨rfl,pos⟩ := test
    exact ⟨pos,mem⟩
  rintro ⟨pos,h⟩
  exact ⟨_,List.mem_filter.mpr ⟨h,by simp [issuedBy,pos]⟩,rfl⟩

theorem distinct (log : Serial d qs) : (numbers x qs).Nodup := by
  induction qs generalizing d with
  | nil => simp [numbers]
  | cons a xs ih =>
    have tail : (numbers x xs).Nodup := log.elim (fun h ↦ ih h.2) (fun h ↦ ih h.2)
    by_cases seen : issuedBy x a = true
    · suffices fresh : issued a ∉ numbers x xs by
        simpa only [numbers,List.filter_cons,seen,↓reduceIte,List.map_cons,List.nodup_cons]
          using And.intro fresh tail
      intro duplicate
      obtain ⟨pos,hit⟩ := mem_numbers.mp duplicate
      exact (Nat.lt_irrefl _) (log.lt_tail (r := .update x (issued a)) hit pos)
    simpa only [numbers,List.filter_cons,seen,Bool.false_eq_true,↓reduceIte] using tail

theorem tick_card (log : Serial d qs) :
    tick x qs = (numbers x qs).toFinset.card := by
  rw [List.toFinset_card_of_nodup (distinct log),numbers,List.length_map,tick,
    List.countP_eq_length_filter]

theorem serial_prefix (log : Serial d qs) (sub : ys <+: qs) : Serial d ys := by
  obtain ⟨zs,rfl⟩ := sub
  induction ys generalizing d with
  | nil => exact True.intro
  | cons a xs ih =>
    rcases log with h | h
    · exact .inl ⟨h.1,ih h.2⟩
    exact .inr ⟨h.1,ih h.2⟩

theorem count_latest {g : DAG} {s : View} (log : EntryLog g qs)
    (serial : Serial 1 qs) (domain : Positive g s)
    (present : i.val+1 ∈ s) (up : Query.update x (i.val+1) ∈ qs)
    (last : ∀ j ∈ s, Query.update x j ∈ qs → j ≤ i.val+1) :
    ordinal qs x i = Timing.counter qs s x := by
  rw [ordinal,tick_card (serial_prefix serial (Pack.through_prefix _ _)),Timing.counter_eq]
  apply congrArg Finset.card
  ext j
  rw [List.mem_toFinset,mem_numbers,mem_rotations]
  constructor
  · rintro ⟨pos,hit⟩
    obtain ⟨turn,le⟩ := (serial.through_iff (r := .update x j) pos).mp hit
    exact ⟨log.prefix domain present up pos turn le,turn⟩
  rintro ⟨old,hit⟩
  have pos := domain.pos j old
  exact ⟨pos,(serial.through_iff (r := .update x j) pos).mpr ⟨hit,last j old hit⟩⟩

theorem count_self (ok : Truth t) (up : Query.update x (i.val+1) ∈ t.log) :
    ordinal t.log x i = Timing.counter t.log (t.dag.atEvent (i.val+1)) x :=
  count_latest ok.log ok.ground.serial (ok.log.toActual.event (Nat.succ_pos _) ⟨x,up⟩)
    (Finset.mem_insert_self ..) up (Archive.LastRotation.self _ _ _ _).2

theorem next_number (ok : Truth t) (up : Query.update x (i.val+1) ∈ t.log) :
    ordinal t.log x i = Timing.counter t.log (t.dag.past (i.val+1)) x + 1 := by
  have out : i.val+1 ∉ t.dag.past (i.val+1) :=
    fun bad ↦ (Nat.lt_irrefl _) (t.dag.ranked bad)
  rw [count_self ok up,Timing.counter,Timing.counter,DAG.atEvent,Finset.filter_insert]
  have seen := Scan.mem_updates.mpr up
  rw [ite_eq_left seen,Finset.card_insert_of_notMem]
  exact fun mem ↦ out (Finset.mem_filter.mp mem).1

theorem count_source (ok : Truth t) (up : Query.update x (i.val+1) ∈ t.log) (other : y ≠ x)
    (active : Roster.active t.dag t.log (i.val+1) y = true)
    (ordered : Timing.InOrder t.log (t.dag.past (i.val+1)) y) :
    localSource q t (i.val+1) y = some
      (if Timing.counter t.log (t.dag.past (i.val+1)) y = 0 then none else
        some (Timing.counter t.log (t.dag.past (i.val+1)) y)) := by
  have op : IsUpdate t.log (i.val+1) := ⟨x,up⟩
  have pos := Nat.succ_pos i.val
  have domain : Positive t.dag (t.dag.past (i.val+1)) :=
    ⟨t.dag.past_closed _,ok.log.past _ pos op⟩
  cases h : Roster.source t.dag t.log (i.val+1) y with
  | none =>
    simp [Roster.source] at h
    simp [Roster.active,h] at active
  | some a =>
    cases a with
    | none =>
      have zero : Timing.counter t.log (t.dag.past (i.val+1)) y = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro yes
        obtain ⟨j,prev,rot⟩ := Timing.counter_pos.mp yes
        exact (ok.ground.cold _ pos op y h).2
          ⟨j,prev,domain.pos _ prev,rot,ordered j prev rot⟩
      rw [ite_eq_left zero]
      exact source_first.mpr h
    | some e =>
      obtain ⟨pe,prior,turn,last⟩ := ok.current _ pos x y up other _ h
      have nonzero := Timing.counter_pos.mpr ⟨e,prior,turn⟩
      have limit := t.dag.ranked prior
      have qi := i.isLt
      let j : Wide.Slot q := ⟨e-1,by omega⟩
      have hj : j.val+1 = e := Nat.sub_add_cancel pe
      rw [ite_eq_right nonzero.ne',source_step (i := j) (by rwa [hj])]
      exact congrArg (fun n ↦ some (some n)) (count_latest ok.log ok.ground.serial domain
        (by rwa [hj]) (by rwa [hj]) fun w prev rot ↦
          (last.2 _ (Finset.mem_insert_of_mem prev) rot).trans hj.ge)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
