module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveBooks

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

theorem breakdown (d : Target.Selectors m q) (C : References m q) (z k : Nat)
    (pos : 1 ≤ k) (le : k ≤ q z+2) (t : Transcript (User (m z))) :
    lost d (screened d) C z k t ↔ late d z k t ∨ Attention.missed d C z k t := by
  constructor
  · rintro ⟨⟨run,hit,blocked⟩,no⟩
    by_cases yes : TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t
    · exact .inr ⟨⟨trivial,run,hit,blocked,yes⟩,no⟩
    exact .inl ⟨pos,le,run,(denied_overdue d z k pos t run.log).mp ⟨hit,yes⟩⟩
  rintro (bad|⟨hit,no⟩)
  · exact late_lost d C z k t bad
  exact ⟨screened_sub d z k t hit,no⟩

theorem split_iff (cmp : Calibrated W d (screened d) R) :
    Flexible q R ↔ Attention.Detectable W d ∧ UniformSmall (mass q W (late d)) := by
  rw [Attention.detectable_iff]
  constructor
  · intro ok
    refine ⟨fun a ↦ ⟨books W d (screened d) ok a,(cmp.loss ok a).mono (Attention.mass_mono ?_)⟩,cmp.late_small ok⟩
    intro z k pos le t h
    exact (breakdown d _ z k pos le t).mpr (.inr h)
  rintro ⟨all,small⟩
  apply cmp.flexible.mpr
  intro a
  obtain ⟨C,few⟩ := all (a+1)
  refine ⟨C,((small.accuracy (a+1)).add few).mono fun z k pos ↦ ?_⟩
  let l := clipped q z k
  refine ((W z l).mono ?_).trans ((W z l).union_le (late d z l) (Attention.missed d C z l))
  exact fun t ↦ (breakdown d C z l (clipped_pos q z pos) (clipped_le q z k) t).mp

end Panels

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
