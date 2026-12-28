module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsErrors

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

variable {C : Storage.Table m q} {s : Finset (Slot q)}
    {F : Fin N → Storage.Table m q}

def pick (B C : Storage.Table m q) (s : Finset (Slot q)) : Storage.Table m q :=
  fun x a ↦ if a ∈ s then C x a else B x a

theorem pick_iff :
    errors (pick B C s) h k i t = ∅ ↔
      errors B h k i t ⊆ s ∧ Disjoint s (errors C h k i t) := by
  rw [eq_empty_iff_forall_notMem,disjoint_left]
  constructor
  · intro no
    constructor
    · intro a mem
      by_contra away
      apply no a
      simpa only [mem_errors,Wrong,pick,away,ite_false] using mem
    intro a inside mem
    apply no a
    simpa only [mem_errors,Wrong,pick,inside,ite_true] using mem
  rintro ⟨sub,free⟩ a mem
  by_cases on : a ∈ s
  · apply free on
    simpa only [mem_errors,Wrong,pick,on,ite_true] using mem
  apply on
  apply sub
  simpa only [mem_errors,Wrong,pick,on,ite_false] using mem

def flip (B : Storage.Table m q) : Storage.Table m q := fun x a ↦ !(B x a)

theorem clean_flip (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (clear : ¬ Locked h k i t) (B : Storage.Table m q) :
    Disjoint (errors B h k i t) (errors (flip B) h k i t) := by
  refine disjoint_left.mpr fun a left right ↦ ?_
  have two := (mem_errors.mp right).2
  simp only [Wrong,flip,Bool.not_eq_false',Bool.not_eq_true'] at two
  rcases (mem_errors.mp left).2 with ⟨x,hold,off⟩|⟨x,read,on⟩ <;>
    rcases two with ⟨y,need,yes⟩|⟨y,due,no⟩
  · have eq := log.unique _ (Nat.succ_pos _) x y hold.update need.update
    subst y
    exact Bool.noConfusion (yes.symm.trans off)
  · exact avoid log hit clear hold due
  · exact avoid log hit clear need read
  obtain ⟨_,_,_,_,up,_⟩ := due_iff.mp read
  obtain ⟨_,_,_,_,rot,_⟩ := due_iff.mp due
  have eq := log.unique _ (Nat.succ_pos _) x y up rot
  subst y
  exact Bool.noConfusion (on.symm.trans no)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
