module

public import Proofs.BeeKEM.Security.SelectLevelsStrataAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Common.Pack (Labeling)
open Cover (touched)
open TracePlan (required)
open Strata (above below debt)
open LeafChoice (blocked)
open Scan (personalEvents issuedAfter lastAdd)

variable {t : Transcript (User m)} {i j : Slot q} {x b : User m} {s : View}
    {k R a l : Nat} {hh : 0 < h} {c u : Coord m q}

def LiveAt (t : Transcript (User m)) (x : User m) (s : View) : Coord m q → Prop
  | .inl b => x = b
  | .inr j => j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ t.log

def stamp (t : Transcript (User m)) (x : User m) (s : View) : Coord m q → Nat
  | .inl _ => lastAdd t.log s x
  | .inr j => j.val+1

theorem last_event (pos : 0 < lastAdd t.log s x) :
    lastAdd t.log s x ∈ s ∧ ∃ b, Query.add b x (lastAdd t.log s x) ∈ t.log := by
  have yes : (Scan.added t.log s x).Nonempty := by
    by_contra! no
    simp [lastAdd,no] at pos
  obtain ⟨r,mem,eq⟩ := Finset.sup_mem_of_nonempty (f := id) yes
  change r = lastAdd t.log s x at eq
  exact Scan.mem_added.mp (eq ▸ mem)

theorem LiveAt.personal (mem : LiveAt t x s c) (pos : 0 < stamp t x s c) :
    stamp t x s c ∈ personalEvents t.log s x := by
  cases c with
  | inl b =>
    obtain ⟨seen,add⟩ := last_event (t := t) (s := s) (x := x) pos
    exact Scan.mem_personalEvents.mpr ⟨seen,.inl add⟩
  | inr j => exact Scan.mem_personalEvents.mpr ⟨mem.1,.inr mem.2⟩

theorem distinct (run : Replay.RealLog q hh k t) (up : Query.update x (j.val+1) ∈ t.log) :
    lastAdd t.log s x ≠ j.val+1 := by
  intro eq
  obtain ⟨_,b,add⟩ := last_event (t := t) (s := s) (x := x) (by omega)
  rw [eq] at add
  cases run with
  | mk K e f d y w B _ _ _ =>
    have log := Roster.aligned_derived (generate m q h hh K e) k (d,y) w B f
    have matchesAt := log.records (j.val+1) (Nat.succ_pos _)
    have l := (matchesAt _ |>.mp (Roster.add_log.mpr add)).2
    have r := (matchesAt _ |>.mp (Roster.update_log.mpr up)).2
    cases l.symm.trans r

theorem injective (run : Replay.RealLog q hh k t) (left : LiveAt t x s c)
    (right : LiveAt t x s u) (eq : stamp t x s c = stamp t x s u) : c = u := by
  cases c with
  | inl b =>
    cases u with
    | inl y => exact congrArg Sum.inl (Eq.trans (Eq.symm left) right)
    | inr j => exact (distinct run right.2 eq).elim
  | inr j =>
    cases u with
    | inl b => exact (distinct run left.2 eq.symm).elim
    | inr l => exact congrArg Sum.inr (Fin.ext (Nat.succ.inj eq))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure
