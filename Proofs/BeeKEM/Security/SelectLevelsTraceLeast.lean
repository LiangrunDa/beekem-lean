module

public import Proofs.BeeKEM.Security.SelectLevelsTracePack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {E : Evidence m q h} {a b : Address m q h} {i j : Slot q}
    {S : Finset (Address m q h)} {M N : Profile m q} {hh : 0 < h}

variable {k k' : Nat} {t : Transcript (User m)}

theorem forced_route (v : (Evidence.byLog q h k t).Valid M) (on : M.mark a = true)
    (path : Route (Evidence.byLog q h k t) a b) : M.mark b = true := by
  induction path with
  | refl => exact on
  | tail _ link ih => exact forced (Evidence.byLog_unique link) (test_of_mark v ih)

theorem extract_valid (v : (Evidence.byLog q h k t).Valid M) (on : M.mark a = true) :
    (Evidence.byLog q h k t).Valid (extract (Evidence.byLog q h k t) a) :=
  valid_of_open fun _ path bad ↦ stop_blocks bad (test_of_mark v (forced_route v on path))

theorem least (v : (Evidence.byLog q h k t).Valid M) (on : M.mark a = true) :
    Contains M (extract (Evidence.byLog q h k t) a) :=
  contains_of_marks fun _ mem ↦ forced_route v on (mem_closure.mp mem)

def required (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) : Profile m q :=
  extract (Evidence.byLog q h 0 t) (Links.root hh i)

def Feasible (h : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  (Evidence.byLog q h 0 t).optimal.keep i = h

theorem required_deep (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    (required hh i t).keep i = h := deep _ _ _

theorem required_cap (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (j : Slot q) :
    (required hh i t).keep j ≤ h := cap _ _

theorem transfer (v : (Evidence.byLog q h k t).Valid M)
    (free : M.leaves.OutsideWallet t.log k') : (Evidence.byLog q h k' t).Valid M := by
  obtain ⟨ini,row⟩ := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp free
  exact ⟨ini,fun j ↦ ⟨row j,(v.2 j).2⟩⟩

theorem valid_iff : (Evidence.byLog q h k t).Valid M ↔
    (Evidence.byLog q h 0 t).Valid M ∧ M.leaves.OutsideWallet t.log k :=
  ⟨fun v ↦ ⟨transfer v (Profile.outside_zero M t),
    Evidence.Valid.wallet_of_view (z := HeaderLog.label (Evidence.separate m q h)) v⟩,
    fun v ↦ transfer v.1 v.2⟩

theorem least_required (hh : 0 < h) (v : (Evidence.byLog q h k t).Valid M)
    (high : h ≤ M.keep i) : Contains M (required hh i t) :=
  least (valid_iff.mp v).1 ((root_mark hh).mpr high)

theorem full_of_valid (v : E.Valid M) (high : h ≤ M.keep i) : E.optimal.keep i = h := by
  have le := v.le_optimal i
  rw [min_eq_right high] at le
  exact le_antisymm (E.optimal_le i) le

theorem required_valid (hh : 0 < h) (ready : Feasible h i t) :
    (Evidence.byLog q h 0 t).Valid (required hh i t) :=
  extract_valid (Evidence.optimal_valid _) ((root_mark hh).mpr (le_of_eq ready.symm))

theorem full_iff (hh : 0 < h) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔
    Feasible h i t ∧ (required hh i t).leaves.OutsideWallet t.log k := by
  constructor
  · intro top
    have v := (Evidence.byLog q h k t).optimal_valid
    obtain ⟨start,free⟩ := valid_iff.mp v
    have sub := (least_required hh v top.ge).leaves
    exact ⟨full_of_valid start top.ge,free.down sub.1 sub.2⟩
  rintro ⟨ready,free⟩
  exact full_of_valid (transfer (required_valid hh ready) free) (required_deep hh i t).ge
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
