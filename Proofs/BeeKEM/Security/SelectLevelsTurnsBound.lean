module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

theorem last_added (pos : 0 < Scan.lastAdd t.log s b) :
    Scan.lastAdd t.log s b ∈ Scan.added t.log s b := by
  by_cases live : (Scan.added t.log s b).Nonempty
  · simpa [Scan.lastAdd] using (sup_mem_of_nonempty (f := id) live)
  simp [Scan.lastAdd,not_nonempty_iff_eq_empty.mp live] at pos

theorem separate (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log) :
    Scan.lastAdd t.log s b ∉ tailRows k t s b := by
  intro mem
  obtain ⟨seen,rot,_⟩ := mem_tail.mp mem
  have pos := run.log.toActual.positive _ _ leak _ seen
  obtain ⟨_,a,add⟩ := Scan.mem_added.mp (last_added pos)
  cases run with
  | mk K e f x y w B limit room inj =>
    have log := Roster.aligned_derived (generate m q h hh K e) k (x,y) w B f
    obtain ⟨_,τ,sent⟩ := update_of_log log pos rot
    obtain ⟨_,eq⟩ := (log.records _ pos _).mp (Roster.add_log.mpr add)
    simp [sent,Roster.erase] at eq

theorem recent_bound {A : View}
    (occurs : ∀ e ∈ A, 0 < e → e ∈ Scan.personalEvents t.log s b)
    (short : ∀ e ∈ A, Scan.issuedAfter t.log s b e < k) : A.card ≤ k := by
  by_cases live : A.Nonempty
  · let e := A.min' live
    have mem : e ∈ A := min'_mem A live
    have sub : A.erase e ⊆ (Scan.personalEvents t.log s b).filter (e < ·) := by
      intro u hu
      obtain ⟨ne,present⟩ := mem_erase.mp hu
      have lt := lt_of_le_of_ne (min'_le A u present) (Ne.symm ne)
      exact mem_filter.mpr ⟨occurs u present (Nat.zero_le _ |>.trans_lt lt),lt⟩
    have lt := (card_le_card sub).trans_lt (short e mem)
    rw [card_erase_add_one mem |>.symm]
    exact lt
  simp [not_nonempty_iff_eq_empty.mp live]

theorem tail_bound (k : Nat) (t : Transcript (User m)) (s : View) (b : User m) :
    (tailRows k t s b).card ≤ k := by
  apply recent_bound (b := b) (t := t) (s := s)
  · intro e mem _
    obtain ⟨seen,up,_⟩ := mem_tail.mp mem
    exact Scan.mem_personalEvents.mpr ⟨seen,.inr up⟩
  exact fun _ mem ↦ (mem_tail.mp mem).2.2

theorem tail_strict (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log)
    (ini : counter t.log s b < restart t s b + k) : (tailRows k t s b).card < k := by
  rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,← card_insert_of_notMem (separate run leak)]
  apply recent_bound (b := b) (t := t) (s := s)
  · intro e mem pos
    rcases mem_insert.mp mem with rfl|old
    · exact Scan.mem_personalEvents.mpr
        ((Scan.mem_added.mp (last_added pos)).imp_right Or.inl)
    obtain ⟨seen,up,_⟩ := mem_tail.mp old
    exact Scan.mem_personalEvents.mpr ⟨seen,.inr up⟩
  intro e mem
  rcases mem_insert.mp mem with rfl|old
  · rw [Scan.after_adds]
    exact initial_iff.mpr ini
  exact (mem_tail.mp old).2.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
