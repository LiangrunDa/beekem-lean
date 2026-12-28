module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

variable {α : Type} {A : Finset (Coord m q)}

def demand (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  chosen (required hh i t)

def Fits (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (A : Finset (Coord m q)) :=
  demand hh i t ⊆ A ∧ Disjoint A (revealed q k t)

def Part (hh : 0 < h) (i : Slot q) (p : Region m) (A : Finset (Coord m q)) : Region m :=
  fun k t ↦ p k t ∧ Fits hh k i t A

def Separated (hh : 0 < h) (i : Slot q) (p : Region m) (α : Type) :=
  ∃ c : α → Finset (Coord m q), ∀ k t, p k t → ∃ a, Fits hh k i t (c a)

theorem part_safe (hh : 0 < h) (i : Slot q) (p : Region m) (A : Finset (Coord m q)) :
    Safe hh i (Part hh i p A) :=
  fun _ _ ht _ _ hr ↦ Disjoint.mono_left ht.2.1 hr.2.2

theorem part_valid (real : Real hh i p) (ok : Aligned hh i p)
    (mem : p k t) (fit : Fits hh k i t A) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i (Part hh i p A))) :=
  handles (real_sub real fun _ _ h ↦ h.1) (ok.sub fun _ _ h ↦ h.1)
    (part_safe hh i p A) ⟨mem,fit⟩

theorem separate (hh : 0 < h) (book : Names.Directory h i p α) : Separated hh i p α := by
  obtain ⟨D,good⟩ := book
  refine ⟨fun a ↦ chosen (encode i (D a)),fun k t ht ↦ ?_⟩
  obtain ⟨a,yes⟩ := good k t ht
  exact ⟨a,access yes⟩

theorem directory_iff (real : Real hh i p) (ok : Aligned hh i p) :
    Names.Directory h i p α ↔ Separated hh i p α := by
  refine ⟨separate hh,?_⟩
  rintro ⟨c,yes⟩
  refine ⟨fun a ↦ seed hh i (Part hh i p (c a)),fun k t ht ↦ ?_⟩
  obtain ⟨a,fit⟩ := yes k t ht
  exact ⟨a,part_valid real ok ht fit⟩

theorem regular_iff (real : Real hh i p) (ok : Aligned hh i p)
    (reg : ∀ k t, p k t → Regular i t) :
    Names.Directory h i p α ↔ ∃ c : α → Finset (Coord m q),
      ∀ k t, p k t → ∃ a, roster i t ⊆ c a ∧ Disjoint (c a) (revealed q k t) := by
  rw [directory_iff real ok,Separated]
  exact exists_congr fun c ↦ forall_congr' fun k ↦ forall_congr' fun t ↦
    forall_congr' fun ht ↦ exists_congr fun a ↦ by
      rw [Fits,demand,(real k t ht).1.current (real k t ht).2 (reg k t ht)]

theorem disjoint_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Disjoint (demand hh i t) (revealed q k t) ↔ CheckedOld hh k i t := by
  rw [demand,← free_iff,← run.checked hit,TracePlan.full_iff hh,and_iff_right (run.ready hit)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
