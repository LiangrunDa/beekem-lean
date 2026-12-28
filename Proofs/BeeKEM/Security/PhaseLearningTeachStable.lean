module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyTeach
public import Proofs.BeeKEM.Security.PhaseLearningTeachCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature throughRow)
open Pack.Feature (Cell)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k D : Nat}

namespace Plan

variable (C : Plan m q B W) {keys : KeysUsed m q B W}
    {x v u : Trace m} {pool : Set (Trace m)}

def Stable : Prop :=
  ∀ ⦃x v⦄, Steady q x v → C.keep x = C.keep v ∧ C.group x = C.group v

variable {C}

theorem Stable.transfers (stable : C.Stable) (same : Steady q x v) :
    C.Transfers keys x u pool k ↔ C.Transfers keys v u pool k := by
  have eq : C.request keys x = C.request keys v := by
    funext r
    exact propext (and_congr_right fun _ ↦ same.report C (stable same).1 (stable same).2 r)
  unfold Transfers Supplies
  rw [eq]

theorem Stable.of_mask (keep : ∀ x v, least q x = least q v → C.keep x = C.keep v)
    (group : ∀ x v, least q x = least q v → C.group x = C.group v) : C.Stable :=
  fun x v h ↦ ⟨keep x v h.least_eq,group x v h.least_eq⟩

def Pairwise (C : Plan m q B W) (k : Nat) (keys : KeysUsed m q B W)
    (pool test : Set (Trace m)) : Prop :=
  ∀ v ∈ test, Game.Accept k true v → C.Transfers keys v v pool k

theorem pairwise_of_compat (listed : ∀ v ∈ pool, Game.Accept k true v →
      Listed keys C v)
    (keep : ∀ v ∈ pool, Game.Accept k true v → C.keep v = true)
    (pairs : ∀ v ∈ pool, Game.Accept k true v → C.Compatible v (C.group v) pool k) :
    C.Pairwise k keys pool pool := by
  intro v hv win
  exact ⟨_,supplies_of_prefix (listed v hv win) (keep v hv win) rfl (fun _ _ ↦ rfl),
    pairs v hv win⟩

end Plan

variable {n Q : Nat} {C : Plan m q B W} {R : Seed n w Q → Trace m}
    {keys : KeysUsed m q B W} {I : Set (Seed n w Q)}

def linked (I : Set (Seed n w Q)) : Set (Seed n w Q) :=
  {j | ∃ i ∈ I, (ticket n w Q i).1 = (ticket n w Q j).1}

theorem checked_iff_pairwise (stable : C.Stable)
    (same : ∀ i j, (ticket n w Q i).1 = (ticket n w Q j).1 → Steady q (R i) (R j)) :
    Checked k C R keys I ↔ C.Pairwise k keys (R '' I) (R '' linked (n := n) (w := w) (Q := Q) I) := by
  constructor
  · rintro ok _ ⟨j,⟨i,hi,eq⟩,rfl⟩ win
    exact (stable.transfers (same i j eq)).mp (ok i hi j eq win)
  intro ok i hi j eq win
  exact (stable.transfers (same i j eq)).mpr (ok _ ⟨j,⟨i,hi,eq⟩,rfl⟩ win)

theorem checked_full (stable : C.Stable)
    (same : ∀ i j, (ticket n w Q i).1 = (ticket n w Q j).1 → Steady q (R i) (R j)) :
    Checked k C R keys Set.univ ↔ C.Pairwise k keys (Set.range R) (Set.range R) := by
  rw [checked_iff_pairwise stable same]
  have full : linked (n := n) (w := w) (Q := Q) Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨x,Set.mem_univ _,rfl⟩
  rw [full, Set.image_univ]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
