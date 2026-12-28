module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsAll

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

theorem required_le (pos : 0 < h) (ready : TracePlan.Feasible h i t)
    (on : (required pos i t).leaves.row a = true) : a ≤ i := by
  have ok := (TracePlan.required_valid pos ready).trim i
  have high : h ≤ (Evidence.trim h i (required pos i t)).keep i := by
    simp [Evidence.trim,TracePlan.required_deep]
  have le := (TracePlan.least_required pos ok high).2 a
  by_contra no
  simp only [Evidence.trim,no,ite_false] at le
  exact Nat.not_lt_of_ge le (of_decide_eq_true on)

theorem lift_row (pos : 0 < h)
    (ok : (BoundedProfile.least h (extend m i) t).value = some M)
    {j : Slot (Reserve.big m q)} (on : M.leaves.row j = true) :
    ∃ a : Slot q, a ≤ i ∧ extend m a = j := by
  obtain ⟨ready,rfl⟩ := AncestorCheck.recovered pos ok
  have le := required_le pos ready on
  exact ⟨⟨j.val,lt_of_le_of_lt (show j.val ≤ i.val from le) i.isLt⟩,le,Fin.ext rfl⟩

def Free (h : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∀ M, (BoundedProfile.least h (extend m i) t).value = some M →
    ∀ x, M.initial x ≠ true

def Needs (h : Nat) (i : Slot q) (t : Transcript (User m)) (a : Slot q) :=
  ∃ M, (BoundedProfile.least h (extend m i) t).value = some M ∧
    M.leaves.row (extend m a) = true

theorem Needs.le (pos : 0 < h) (need : Needs h i t a) : a ≤ i := by
  obtain ⟨M,ok,on⟩ := need
  obtain ⟨ready,rfl⟩ := AncestorCheck.recovered pos ok
  change extend m a ≤ extend m i
  exact required_le pos ready on

theorem safe_iff (pos : 0 < h) :
    Safe h (rows B i) (extend m i) t ↔ Free h i t ∧
      ∀ a, Needs h i t a → ∀ x, Query.update x (a.val+1) ∈ t.log → B x a = true := by
  constructor
  · intro safe
    refine ⟨fun M found ↦ (safe M found).1,fun a need x up ↦ ?_⟩
    have le := need.le pos
    obtain ⟨M,ok,on⟩ := need
    exact (Storage.rows_at B x le).symm.trans ((safe M ok).2 _ on x up)
  rintro ⟨init,held⟩ M ok
  refine ⟨init M ok,fun j on x up ↦ ?_⟩
  obtain ⟨a,le,rfl⟩ := lift_row pos ok on
  exact (Storage.rows_at B x le).trans (held a ⟨M,ok,on⟩ _ up)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
