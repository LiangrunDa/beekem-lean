module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveRates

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

theorem Calibrated.flexible (cmp : Calibrated W d p R) :
    Flexible q R ↔ ∀ a, ∃ C : References m q, Accuracy a (mass q W (lost d p C)) := by
  constructor
  · intro pass a
    obtain ⟨L,pl,ok⟩ := pass a
    exact ⟨_,cmp.accurate pl ok⟩
  intro all a
  obtain ⟨C,ok⟩ := all (a+1)
  exact ⟨C.width,C.poly,cmp.test ok⟩

theorem Calibrated.fixed (cmp : Calibrated W d p R) :
    Fixed q R ↔ ∃ C : References m q, UniformSmall (mass q W (lost d p C)) := by
  constructor
  · rintro ⟨L,pl,all⟩
    exact ⟨optimum W d p pl,UniformSmall.iff_accuracy.mpr fun a ↦ cmp.accurate pl (all a)⟩
  rintro ⟨C,ok⟩
  exact ⟨C.width,C.poly,fun a ↦ cmp.test (ok.accuracy (a+1))⟩

theorem calibrated_iff (cmp : Calibrated W d (Attention.eligible d) R) :
    Flexible q R ↔ Attention.Detectable W d :=
  cmp.flexible.trans Attention.detectable_iff.symm

theorem eligible_legal (d : Target.Selectors m q) : Legal d (Attention.eligible d) :=
  fun _ _ _ hit ↦ ⟨hit.2.1,hit.2.2.1⟩

def screened (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Replay.RealLog (q z) (Varying.positive q z) k t ∧ Shapes.needs d z k t

theorem screened_legal (d : Target.Selectors m q) : Legal d (screened d) :=
  fun _ _ _ hit ↦ ⟨hit.1,hit.2.1⟩

theorem screened_sub (d : Target.Selectors m q) :
    ∀ z k t, Attention.eligible d z k t → screened d z k t :=
  fun _ _ _ hit ↦ ⟨hit.2.1,hit.2.2.1,hit.2.2.2.1⟩

theorem Fixed.flexible (yes : Fixed q R) : Flexible q R :=
  let ⟨L,pl,all⟩ := yes
  fun a ↦ ⟨L,pl,all a⟩

end Panels

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
