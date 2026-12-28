module

public import Proofs.BeeKEM.Security.PhaseCostPruneSimultaneous

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} (A : Setup P bits)

open SingleChallenge

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z)

theorem bound_law (z : Nat)
    {E : Set (Draw (P z) (m z) (q z) (h z) × (Nat → Bits (bits z)))}
    (sub : ∀ ω ∈ E, ¬ A.Works m q h hh z ω.1) :
    SingleChallenge.law (draws (A.S z) (m z) (q z) (h z)) (uniform (bits z)) E ≤
      draws (A.S z) (m z) (q z) (h z) {x | ¬ A.Works m q h hh z x} := by
  have left : MeasurePreserving Prod.fst
      (SingleChallenge.law (draws (A.S z) (m z) (q z) (h z)) (uniform (bits z)))
      (draws (A.S z) (m z) (q z) (h z)) := measurePreserving_fst
  refine le_trans
    (measure_mono (t := Prod.fst ⁻¹' {x | ¬ A.Works m q h hh z x}) (fun {ω} e ↦ sub ω e)) ?_
  exact (Measure.le_map_apply left.measurable.aemeasurable _).trans_eq
    (congrArg (fun μ : Measure (Draw (P z) (m z) (q z) (h z)) ↦ μ {x | ¬ A.Works m q h hh z x}) left.map_eq)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible A.honestError)

include pm pq ph room small

theorem raw_reliable {X : Actors P bits m} (limit : ∀ z, Game.QueryBound (X z) (q z+1)) :
    Reliable m q h hh A.K A.e A.S X := by
  refine ⟨_,A.simultaneous hh pm pq ph room small,fun z k _ w ↦ ?_⟩
  apply bound_law
  intro ω bad all
  have good := (all ω.2 k w (X z) (limit z)).1
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

theorem flex_reliable {X : Derived.Actors P bits m q}
    (limit : ∀ z t, Game.QueryBound (X z t) (q z+1)) :
    Derived.Reliable m q h hh A.K A.e A.S X A.enc A.decode := by
  refine ⟨_,A.simultaneous hh pm pq ph room small,fun z k _ w ↦ ?_⟩
  apply bound_law
  intro ω bad all
  let t := Derived.tags ω.1
  have good := (all ω.2 k w (X z t) (limit z t)).2 (Derived.transform (A.enc z) (A.decode z))
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Setup
