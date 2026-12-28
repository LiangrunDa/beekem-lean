module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsLocked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Finset
open Storage (rows due due_iff)
open TracePlan (required)
variable {a b : Slot q} {x y : User m} {B : Storage.Table m q}
    {M : Profile m (Reserve.big m q)} {N L : Nat}

theorem open_iff (pos : 0 < h) :
    ¬ Locked h k i t ↔ Free h i t ∧
      ∀ M, (BoundedProfile.least h (extend m i) t).value = some M →
        Online.Cuts.Full pos k (extend m i) t := by
  constructor
  · intro clear
    have off : Free h i t := Classical.byContradiction fun bad ↦ clear (.inl bad)
    refine ⟨off,fun M found ↦ (TracePlan.full_iff pos).mpr ?_⟩
    obtain ⟨ready,eq⟩ := AncestorCheck.recovered pos found
    rw [eq]
    refine ⟨ready,fun x s leak ↦ ⟨fun on ↦ (off _ found x on).elim,?_⟩⟩
    intro j on seen up
    obtain ⟨a,le,rfl⟩ := lift_row pos found on
    exact le_of_not_gt fun lt ↦ clear (.inr ⟨x,a,⟨M,found,on⟩,
      due_iff.mpr ⟨le,s,leak,seen,up,lt⟩⟩)
  rintro ⟨off,full⟩ (bad | ⟨x,a,⟨M,found,on⟩,read⟩)
  · exact bad off
  obtain ⟨_,s,leak,seen,up,young⟩ := due_iff.mp read
  have free := ((TracePlan.full_iff pos).mp (full M found)).2
  rw [(AncestorCheck.recovered pos found).2] at free
  exact young.not_ge ((free x s leak).2 _ on seen up)

theorem no_table_iff (pos : 0 < h) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (found : (BoundedProfile.least h (extend m i) t).value = some M) :
    (∀ B, ¬ Works B h k i t) ↔
      (∃ x, M.initial x = true) ∨ ¬ Online.Cuts.Full pos k (extend m i) t := by
  rw [← not_exists,exists_works pos log hit,open_iff pos,Free]
  simp only [found,Option.some.injEq,forall_eq']
  rw [not_and_or,not_forall]
  simp only [ne_eq,not_not]

theorem must_precede (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (read : due k i t x a = true) : a < i := by
  obtain ⟨le,_,_,_,up,_⟩ := due_iff.mp read
  refine lt_of_le_of_ne le ?_
  rintro rfl
  exact Storage.due_not_last log hit read
    (le_antisymm Reserve.tip_le (Reserve.le_tip (mem_insert_self ..) up))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
