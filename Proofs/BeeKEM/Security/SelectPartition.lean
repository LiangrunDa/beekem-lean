module

public import Proofs.BeeKEM.Security.ScreenScore
public import Proofs.BeeKEM.Security.WideAddress

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path

abbrev Partition (m q L : Nat) := Slot q → Transcript (User m) → Fin L

variable {P : Suite} {Ω : Type} {m n q L : Nat}

def accept (part : Partition m q L) (k : Nat) (i : Slot q) (r : Fin L)
    (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ part i t = r

def judge (part : Partition m q L) (k : Nat) (i : Slot q) (r : Fin L)
    (t : Transcript (User m)) : Bool :=
  Screen.judge k i.val t && decide (part i t = r)

theorem judge_iff (part : Partition m q L) (k : Nat) (i : Slot q) (r : Fin L)
    (t : Transcript (User m)) : judge part k i r t = true ↔ accept part k i r t := by
  rw [judge, Bool.and_eq_true, Screen.judge_iff, decide_eq_true_eq, accept]

variable (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Game.Player (User m) (Archive.Response (User m) P n)) (k : Nat)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (part : Partition m q L)

noncomputable def slice (i : Slot q) (r : Fin L) (b : Bool) : ℝ :=
  (law μ (uniform n)).real (Position.stage (D.derivedView f B k) (accept part k i r)
    (if b then i.val else i.val+1))

theorem slice_sum (i : Slot q) (b : Bool) :
    Screen.slice D f B k μ i.val b = ∑ r, slice D f B k μ part i r b := by
  let T := D.derivedView f B k
  let c := if b then i.val else i.val + 1
  let F := fun r ↦ Position.stage T (accept part k i r) c
  have cover : Position.stage T (Screen.Accept k i.val) c = ⋃ r, F r := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  change (law μ (uniform n)).real (Position.stage T (Screen.Accept k i.val) c) = _
  rw [cover]
  exact measureReal_iUnion_fintype (fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦
      ne (a.2.symm.trans b.2))
    (fun r ↦ (Position.stage_past T (accept part k i r) c).measurableSet)

theorem sum (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) =
      ∑ i : Slot q, ∑ r : Fin L, diff (slice D f B k μ part i r) := by
  rw [Screen.sum D f B k μ queries]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diff, slice_sum D f B k μ part i true, slice_sum D f B k μ part i false,
    ← Finset.sum_sub_distrib]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select
