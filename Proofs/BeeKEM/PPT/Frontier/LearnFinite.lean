module

public import Proofs.BeeKEM.PPT.Frontier.LearnBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem side_valid (S : Setup P bits) (m q : Nat → Nat) (z : Nat)
    (j : Fin (2 ^ width S m q z)) :
    Wide.Valid (S.K z) (side S m q z j).1.1.1 := by
  let h := Varying.height q z
  let μ := draws (S.S z) (m z) (q z) h
  let t := Position.block (uniform (bits z)) (q z+1)
  have grid : MeasurePreserving Prod.fst (Plain.reserve (S.S z) (bits z) (m z) (q z) h)
      (sideLaw (S.S z) (bits z) (m z) (q z) h) := measurePreserving_fst
  have challenge : MeasurePreserving Prod.fst (sideLaw (S.S z) (bits z) (m z) (q z) h)
      (μ.prod t) := measurePreserving_fst
  have protocol : MeasurePreserving Prod.fst (μ.prod t) μ := measurePreserving_fst
  have law := protocol.comp (challenge.comp (grid.comp (side_law S m q z)))
  have valid := law.quasiMeasurePreserving.ae (Wide.valid (S.S z) (m z) (q z) h (S.consistent z))
  refine ae_iff_of_countable.mp valid j ?_
  rw [finite, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ j)]
  exact (ENNReal.inv_pos.mpr (by finiteness)).ne'

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Classical in
theorem side_mean (S : Setup P bits) (m q : Nat → Nat) (z : Nat)
    (E : Plain.Tapes P bits m q (Varying.height q) z → Prop) :
    (Plain.reserve (S.S z) (bits z) (m z) (q z) (Varying.height q z)).real {s | E s} =
      mean (fun j ↦ if E (side S m q z j) then (1 : ℝ) else 0) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  have law : MeasurePreserving (side S m q z) (finite (Fin (2 ^ width S m q z)))
      (Plain.reserve (S.S z) (bits z) (m z) (q z) (Varying.height q z)) := side_law S m q z
  rw [← law.measureReal_preimage (Set.to_countable {s | E s}).measurableSet.nullMeasurableSet,
    Phase.Learning.finite_real]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
