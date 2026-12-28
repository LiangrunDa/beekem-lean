module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeeds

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

def Hold (h : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) (a : Slot q) :=
  Storage.last i t x = a.val+1 ∨ Needs h i t a ∧ Query.update x (a.val+1) ∈ t.log

def Locked (h k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ¬ Free h i t ∨ ∃ x a, Needs h i t a ∧ due k i t x a = true

theorem works_iff (pos : 0 < h) :
    Works B h k i t ↔ Free h i t ∧
      (∀ x a, Hold h i t x a → B x a = true) ∧
      (∀ x a, due k i t x a = true → B x a = false) := by
  rw [Works,safe_iff pos]
  constructor
  · rintro ⟨⟨last,off⟩,no,on⟩
    exact ⟨no,fun x a keep ↦ keep.elim (last x a) (fun need ↦ on a need.1 x need.2),off⟩
  rintro ⟨no,on,off⟩
  exact ⟨⟨fun x a eq ↦ on x a (.inl eq),off⟩,no,fun a need x up ↦ on x a (.inr ⟨need,up⟩)⟩

theorem Hold.update (keep : Hold h i t x a) : Query.update x (a.val+1) ∈ t.log := by
  rcases keep with eq | ⟨_,up⟩
  · have pos : 0 < Storage.last i t x := eq.symm ▸ Nat.succ_pos _
    rw [← eq]
    exact (Reserve.tip_mem pos).2
  exact up

theorem Works.opened (works : Works B h k i t) (pos : 0 < h) : ¬ Locked h k i t := by
  obtain ⟨no,on,off⟩ := (works_iff pos).mp works
  rintro (bad|⟨x,a,need,read⟩)
  · exact bad no
  obtain ⟨_,_,_,_,up,_⟩ := due_iff.mp read
  exact Bool.noConfusion ((on x a (.inr ⟨need,up⟩)).symm.trans (off x a read))

theorem avoid (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (open' : ¬ Locked h k i t) (keep : Hold h i t x a) (read : due k i t y a = true) : False := by
  obtain ⟨_,_,_,_,up,_⟩ := due_iff.mp read
  have eq := log.unique _ (Nat.succ_pos _) x y keep.update up
  subst y
  exact keep.elim (Storage.due_not_last log hit read) (fun on ↦ open' (.inr ⟨x,a,on.1,read⟩))

theorem exists_works (pos : 0 < h) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ B, Works B h k i t) ↔ ¬ Locked h k i t := by
  classical
  refine ⟨fun ⟨_,yes⟩ ↦ yes.opened pos,fun clear ↦ ?_⟩
  refine ⟨fun x a ↦ decide (Hold h i t x a),(works_iff pos).mpr ⟨?_,?_,?_⟩⟩
  · exact Classical.byContradiction fun no ↦ clear (.inl no)
  · exact fun _ _ hold ↦ decide_eq_true hold
  exact fun _ _ read ↦ decide_eq_false fun keep ↦ avoid log hit clear keep read

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
