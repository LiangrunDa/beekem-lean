module

public import Proofs.BeeKEM.Security.SelectLevelsLeafPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

open Common.Pack (Labeling)
open TracePlan (chosen mem_chosen)
open Replay.Nearby (blank)

def exposed (t : Transcript (User m)) :=
  ((Scan.leaks t.log).map Prod.fst).toFinset

def blocked (k : Nat) (t : Transcript (User m)) :=
  univ.filter fun b : User m ↦ Labeling.permitted (q := 0) k t (.inl b) = false

theorem mem_exposed : b ∈ exposed t ↔ ∃ s, Query.compromise b s ∈ t.log := by
  simp only [exposed,List.mem_toFinset,List.mem_map,Prod.exists,Scan.mem_leaks]
  simp

theorem mem_blocked : b ∈ blocked k t ↔ (Evidence.byLog q h k t).initial b = false := by
  rw [blocked,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem blocked_subset (k : Nat) (t : Transcript (User m)) :
    blocked k t ⊆ exposed t := by
  intro b mem
  rw [mem_exposed]
  by_contra none
  have ok := Labeling.permitted_initial (q := 0) (k := k) (v := t) (x := b) |>.mpr
    (fun s leak ↦ (none ⟨s,leak⟩).elim)
  exact Bool.noConfusion (ok.symm.trans (mem_filter.mp mem).2)

theorem initial_true (M : Profile m q) :
    initialCosts (Evidence.byLog q h k t) M i t true = blocked k t := by
  ext b
  rw [initialCosts,mem_filter,ite_eq_left rfl]
  refine ⟨fun both ↦ (mem_blocked (q := q) (h := h)).mpr both.2,fun mem ↦ ⟨?_,mem_blocked.mp mem⟩⟩
  obtain ⟨s,leak⟩ := mem_exposed.mp (blocked_subset k t mem)
  exact mem_toLeft.mpr (Cover.of_leak leak)

theorem positive_subset (E : Evidence m q h) (M : Profile m q) (i : Slot q)
    (t : Transcript (User m)) :
    rowCosts E M i t false ⊆ (chosen M).toRight.erase i := by
  intro j mem
  obtain ⟨hit,on⟩ := mem_filter.mp mem
  refine mem_erase.mpr ⟨(Replay.Nearby.before (t := t) (mem_toRight.mp hit)).ne,
    mem_toRight.mpr (mem_chosen.mpr ?_)⟩
  exact decide_eq_true (show 0 < M.keep j from on)

theorem price_bound (hh : 0 < h) :
    price hh k i t ≤ (blocked k t).card + ((chosen (required hh i t)).toRight.erase i).card := by
  have le := price_le (i := i) (t := t) (k := k) hh true false
  rw [initial_true] at le
  exact le.trans (Nat.add_le_add_left (card_le_card (positive_subset ..)) _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
