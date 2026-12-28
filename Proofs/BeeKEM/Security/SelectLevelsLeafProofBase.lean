module

public import Proofs.BeeKEM.Security.SelectLevelsBandsAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

def base (t : Transcript (User m)) (a : Address m q h) :=
  TracePlan.extract (Evidence.byLog q h 0 t) a

theorem base_start (t : Transcript (User m)) (a : Address m q h) :
    (base t a).mark a = true := TracePlan.start _ _

theorem base_valid (run : Replay.RealLog q hh k t) (a : Address m q h) :
    (Evidence.byLog q h 0 t).Valid (base t a) := by
  have all := (Strata.flat_graded m q (Fin.last h)).valid run
  apply TracePlan.extract_valid all
  rcases a with _|_|⟨j,w⟩
  · rfl
  · rfl
  exact decide_eq_true w.isLt

theorem base_iff (run : Replay.RealLog q hh k t) :
    (Evidence.byLog q h k t).optimal.mark a = true ↔
      (base t a).leaves.OutsideWallet t.log k := by
  constructor
  · intro on
    obtain ⟨ok,free⟩ := TracePlan.valid_iff.mp (Evidence.byLog q h k t).optimal_valid
    have sub := (TracePlan.least ok on).leaves
    exact free.down sub.1 sub.2
  exact fun free ↦ (TracePlan.transfer (base_valid run a) free).mark_optimal (base_start t a)

theorem without_iff (t : Transcript (User m)) (a : Address m q h) (c : Coord m q) :
    Contains (without h c) (base t a) ↔ value (base t a).leaves c = false := by
  have cap : ∀ j, (base t a).keep j ≤ h := TracePlan.cap _
  cases c with
  | inl x =>
    constructor
    · intro sub
      exact Bool.eq_false_iff.mpr fun on ↦ (of_decide_eq_true (sub.1 x on)) rfl
    intro off
    refine ⟨fun y on ↦ decide_eq_true ?_,cap⟩
    rintro rfl
    exact Bool.noConfusion (on.symm.trans off)
  | inr j =>
    simp only [value,Sum.elim_inr,Profile.leaves,decide_eq_false_iff_not,not_lt]
    constructor
    · intro sub
      simpa only [without,BoundedProfile.exceptRow,ite_true] using sub.2 j
    intro zero
    refine ⟨fun _ _ ↦ rfl,fun w ↦ ?_⟩
    by_cases eq : w = j
    · subst w
      simpa only [without,BoundedProfile.exceptRow,ite_true] using zero
    simpa only [without,BoundedProfile.exceptRow,ite_eq_right eq] using cap w

theorem restrict_iff (run : Replay.RealLog q hh k t) (a : Address m q h) (B : Profile m q) :
    (restrict (Evidence.byLog q h 0 t) B).optimal.mark a = true ↔ Contains B (base t a) := by
  constructor
  · intro on
    obtain ⟨valid,box⟩ := BoundedProfile.valid_iff.mp
      (restrict (Evidence.byLog q h 0 t) B).optimal_valid
    have sub := TracePlan.least valid on
    exact ⟨fun x use ↦ box.1 x (sub.1 x use),fun j ↦ (sub.2 j).trans (box.2 j)⟩
  intro box
  exact (BoundedProfile.valid_iff.mpr ⟨base_valid run a,box⟩).mark_optimal (base_start t a)

theorem single_iff (run : Replay.RealLog q hh k t) (a : Address m q h) (c : Coord m q) :
    (restrict (Evidence.byLog q h 0 t) (without h c)).optimal.mark a = true ↔
      value (base t a).leaves c = false :=
  (restrict_iff run a _).trans (without_iff t a c)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
