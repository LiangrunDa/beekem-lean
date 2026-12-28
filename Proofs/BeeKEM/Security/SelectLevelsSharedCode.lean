module

public import Proofs.BeeKEM.Security.SelectLevelsSharedChoice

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

def region (hh : 0 < h) (i : Slot q) (D : Template m q) : Region m :=
  fun k t ↦ Replay.RealLog q hh k t ∧ Screen.Accept k i.val t ∧ Accepts hh k i t D

noncomputable def code (hh : 0 < h) (i : Slot q) (D : Template m q) :=
  seed hh i (region hh i D)

theorem valid {D : Template m q} (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Accepts hh k i t D) :
    (Evidence.byLog q h k t).Valid (encode i (code hh i D)) := by
  have real : Real hh i (region hh i D) := fun _ _ ht ↦ ⟨ht.1,ht.2.1⟩
  have all : ∀ l r, region hh i D l r → Accepts hh l i r D := fun _ _ hr ↦ hr.2.2
  exact handles real (aligned real fun l r hr ↦ (all l r hr).1)
    (template_iff.mp ⟨D,all⟩).2 ⟨run,hit,ok⟩

theorem minimal {D : Template m q} {c : Seed m q h} (mem : region hh i D k t)
    (fits : ∀ l r, region hh i D l r → (Evidence.byLog q h l r).Valid (encode i c)) :
    Contains (encode i c) (encode i (code hh i D)) :=
  least_seed (fun _ _ ht ↦ ⟨ht.1,ht.2.1⟩) mem fits

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
