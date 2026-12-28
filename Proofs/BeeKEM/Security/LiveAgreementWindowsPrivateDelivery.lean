module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateRun
public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingAgreementSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

open scoped ENNReal

theorem discard {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E F Bad : Set Ω} (old : F ⊆ E) (sub : E ⊆ F ∪ Bad) (s : ℝ) :
    ENNReal.ofReal |μ.real F - s| ≤ ENNReal.ofReal |μ.real E - s| + μ Bad := by
  have l : μ.real F ≤ μ.real E := measureReal_mono old
  have u : μ.real E ≤ μ.real F + μ.real Bad :=
    (measureReal_mono sub).trans (measureReal_union_le _ _)
  have bound : |μ.real F - s| ≤ |μ.real E - s| + μ.real Bad := by
    have hn : 0 ≤ μ.real Bad := measureReal_nonneg
    have lt := le_abs_self (μ.real E - s)
    have gt := neg_le_abs (μ.real E - s)
    apply abs_le.mpr
    constructor <;> linarith
  refine (ENNReal.ofReal_le_ofReal bound).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [show μ.real Bad = (μ Bad).toReal from rfl,ENNReal.ofReal_toReal (measure_ne_top μ Bad)]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Sampling.Setup P bits) (hh : ∀ z, 0 < h z)
    (m q r : Nat → Nat)

local notation "μ" => Phase.Private.distribution S m q h r

theorem operational_loss (z : Nat)
    (E : Set (Phase.Private.Sample P bits m q h r z)) (s : ℝ) :
    ENNReal.ofReal |(μ z).real {x | x ∈ E ∧ Universal (hh z) (S.K z) (S.e z) x.2.1} - s| ≤
      ENNReal.ofReal |(μ z).real E - s| + S.agreementError m q h hh z := by
  let Bad := {x : Draw (P z) (m z) (q z) (h z) | ¬ Universal (hh z) (S.K z) (S.e z) x}
  have snd : MeasurePreserving Prod.snd (μ z)
      (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) := measurePreserving_snd
  have drop : MeasurePreserving (Prod.fst ∘ Prod.snd) (μ z)
      (draws (S.S z) (m z) (q z) (h z)) :=
    MeasurePreserving.comp measurePreserving_fst snd
  have le := Measure.le_map_apply («μ» := μ z) drop.measurable.aemeasurable Bad
  rw [drop.map_eq] at le
  refine (discard («μ» := μ z) (E := E)
    (F := {x | x ∈ E ∧ Universal (hh z) (S.K z) (S.e z) x.2.1})
    (Bad := (Prod.fst ∘ Prod.snd) ⁻¹' Bad) (fun _ h ↦ h.1) ?_ s).trans
    (add_le_add le_rfl le)
  intro x mem
  exact or_iff_not_imp_right.mpr (fun good ↦ ⟨mem,not_not.mp good⟩)

theorem operational_close
    (live : S.Operational m q h hh)
    (E : ∀ z, Nat → Set (Phase.Private.Sample P bits m q h r z)) (s : Nat → Nat → ℝ)
    (small : UniformSmall (fun z k ↦ ENNReal.ofReal |(μ z).real (E z k) - s z k|)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal
      |(μ z).real {x | x ∈ E z k ∧ Universal (hh z) (S.K z) (S.e z) x.2.1} - s z k|) :=
  (small.add (p := fun z k ↦ ENNReal.ofReal |(μ z).real (E z k) - s z k|)
    (q := fun z _ ↦ S.agreementError m q h hh z)
    ⟨_,live.protocol,fun _ _ _ ↦ le_rfl⟩).mono fun z k _ ↦ operational_loss S hh m q r z (E z k) (s z k)

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
