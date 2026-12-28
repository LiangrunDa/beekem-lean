module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

open Neighborhood (value extra Sub)
open Wallet (necessary mem_necessary)

def blank (m q h : Nat) : Seed m q h := (fun _ ↦ false,fun _ ↦ 0)

def origin (m q h : Nat) (_ : Fin 1) := blank m q h

def active (i : Slot q) (M : Profile m q) := extra i M.leaves

variable {i : Slot q} {M N : Profile m q} {a : Coord m q} {t : Transcript (User m)}

theorem mem_active : a ∈ active i M ↔ a ≠ .inr i ∧ value M.leaves a = true := by
  simp [active,extra]

theorem active_mono (le : Sub M.leaves N.leaves) : active i M ⊆ active i N := by
  intro a hit
  obtain ⟨ne,yes⟩ := mem_active.mp hit
  exact mem_active.mpr ⟨ne,le.atCoord a yes⟩

theorem different_blank (h : Nat) (M : Profile m q) (a : Coord m q) :
    different (blank m q h) M a = value M.leaves a := by
  apply Bool.eq_iff_iff.mpr
  cases a with
  | inl u =>
    change decide (false ≠ M.initial u) = true ↔ M.initial u = true
    cases M.initial u <;> decide
  | inr j =>
    change decide (0 ≠ M.keep j) = true ↔ decide (0 < M.keep j) = true
    simp only [decide_eq_true_eq]
    omega

theorem edits_blank (h : Nat) (i : Slot q) (t : Transcript (User m)) (M : Profile m q) :
    edits i t (blank m q h) M = touched i t.log ∩ active i M := by
  ext a
  simp only [edits,Biased.used,mem_filter,different_blank,mem_inter,mem_active]
  refine ⟨fun p ↦ ⟨p.1,?_,p.2⟩,fun p ↦ ⟨p.1,p.2.2⟩⟩
  intro eq
  subst a
  exact (lt_irrefl i) (before p.1)

theorem necessary_touched (i : Slot q) (t : Transcript (User m)) :
    necessary i t ⊆ touched i t.log := by
  intro a mem
  obtain ⟨ne,hit⟩ := mem_necessary.mp mem
  rcases a with u|j
  · exact Mixed.initial_mem (le_refl i) hit
  have le : j ≤ i := (rosterLeast_row.mp hit).depends.le
  exact Mixed.update_mem (le_refl i) (lt_of_le_of_ne le fun eq ↦ ne (congrArg Sum.inr eq)) hit

theorem history_bound {v : BeeKEM.Sample (User m) P} (log : Roster.Aligned v t.dag t.log)
    (i : Slot q) : (necessary i t).card ≤ min ((t.dag.past (i.val+1)).card+1) (i.val+1) := by
  have le := Wallet.necessary_card log i
  have sub : insert 0 (t.dag.past (i.val+1)) ⊆ range (i.val+1) := by
    intro u mem
    rcases mem_insert.mp mem with rfl | h
    · exact mem_range.mpr (Nat.succ_pos _)
    exact mem_range.mpr (t.dag.ranked h)
  exact le_min (le.trans (card_insert_le ..)) (le.trans ((card_le_card sub).trans_eq (card_range _)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
