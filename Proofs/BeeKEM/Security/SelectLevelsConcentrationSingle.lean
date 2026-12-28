module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationDirectory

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

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}

theorem dominant (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :
    ∃ c : Single m q, ∀ z k i,
      (W z k).value (fun t ↦ p z k t ∧ serves d z k i t) ≤
        (W z k).value (captured d p c z k) := by
  choose c yes using fun z k ↦ (W z k).best (p z k) (serves d z k)
  exact ⟨c,yes⟩

theorem covered_le (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (sub : ∀ z k t, p z k t → eligible d z k t) :
    ∃ c : Single m q, ∀ C : References m q, ∀ z k,
      mass q W p z k ≤ mass q W (missed d C) z k +
        (C.width z : ℝ≥0∞) * mass q W (captured d p c) z k := by
  obtain ⟨c,hi⟩ := dominant W d p
  refine ⟨c,fun C z k ↦ ?_⟩
  let j := clipped q z k
  have bound := (W z j).directory_le (serves d z j) (p z j) (C.table z j) (hi z j)
  exact bound.trans (add_le_add ((W z j).mono fun t hx ↦ ⟨sub z j t hx.1,hx.2⟩) le_rfl)

theorem Directories.detectable (ok : Directories W d) : Detectable W d := by
  intro p sub none
  obtain ⟨c,rate⟩ := covered_le W d p sub
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨C,small⟩ := ok a
  exact ⟨_,_,small,(none c).mul_poly C.poly,fun z k _ ↦ rate C z k⟩

theorem Local.detectable (ok : Local W d) : Detectable W d :=
  ok.directories.detectable

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
