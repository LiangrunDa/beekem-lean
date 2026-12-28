module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Panels

open Attention (Law mass noEdit)

variable {d : Target.Selectors m q} {W : Law m} {p : PublicEvent m}
    {C : References m q} {R : Rates} {a : Nat}

noncomputable def Flexible.width (pass : Flexible q R) (a : Nat) := (pass a).choose

theorem Flexible.poly (pass : Flexible q R) (a : Nat) : PolyBound (pass.width a) :=
  (pass a).choose_spec.1

noncomputable def books (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (pass : Flexible q R) (a : Nat) := optimum W d p (pass.poly a)

theorem Calibrated.loss (cmp : Calibrated W d p R) (pass : Flexible q R) (a : Nat) :
    Accuracy a (mass q W (lost d p (books W d p pass a))) :=
  cmp.accurate (pass.poly a) (pass a).choose_spec.2

theorem between (C : References m q) (sub : ∀ z k t, Attention.eligible d z k t → p z k t) :
    BetweenEvents q (overdue d) (C.pending noEdit d) (lost d p C) := by
  intro z k pos le t run
  have eq := Attention.pending_iff C d z k pos le t run
  refine ⟨fun late ↦ eq.mpr (.inl late),fun pending ↦ ?_⟩
  rcases eq.mp pending with late|⟨hit,no⟩
  · exact .inl late
  exact .inr ⟨sub z k t hit,no⟩

def late (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ 1 ≤ k ∧ k ≤ q z + 2 ∧ Replay.RealLog (q z) (Varying.positive q z) k t ∧ overdue d z k t

theorem late_sub (d : Target.Selectors m q) : RealSub q (overdue d) (late d) :=
  fun _ _ pos le _ run yes ↦ ⟨pos,le,run,yes⟩

theorem late_lost (d : Target.Selectors m q) (C : References m q) :
    ∀ z k t, late d z k t → lost d (screened d) C z k t := by
  rintro z k t ⟨pos,le,run,yes⟩
  have hit := (Attention.pending_iff C d z k pos le t run).mpr (.inl yes)
  refine ⟨⟨run,hit.1,hit.2.2⟩,fun j good ↦ ?_⟩
  exact hit.2.1 ((Attention.covered_iff (d := d) (C := C) run).mpr ⟨j,good⟩)

theorem Calibrated.late_small (cmp : Calibrated W d (screened d) R) (pass : Flexible q R) :
    UniformSmall (mass q W (late d)) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  exact (cmp.loss pass a).mono (Attention.mass_mono fun _ _ _ _ _ ↦ late_lost d _ _ _ _)

end Panels

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
