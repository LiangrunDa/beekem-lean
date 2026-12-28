module

public import Proofs.BeeKEM.Security.FlexStage
public import Proofs.BeeKEM.Security.FlexRefresh
public import Proofs.BeeKEM.Security.WaveAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Delivery

open MeasureTheory Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat} (D : Delivery P W n h N)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def rate (i : Fin h) (key msg : Bool) : ℝ :=
  (tapes S n h N N).real {t | D.evaluate i key msg t = true}

theorem se_law (i : Fin h) (b : Bool) : cpa (tapes S n h N) (D.se i) b = D.rate S i false b := rfl

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem stage (i : Fin h) (b : Bool) : D.rate S i b b = D.prob S (cut i b) := by
  let E := {x | D.run (cut i b) x = true}
  have pre : {t | D.evaluate i b b t = true} = refresh i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (D.evaluate_eq i b t))
  rw [rate, pre, prob]
  exact (refresh_preserving S n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

variable (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include root in
theorem nike_law (i : Fin h) (b : Bool) : hkr (tapes S n h N) (D.nike i) b = D.rate S i b true := by
  let E := {t | D.evaluate i b true t = true}
  have pre : {x | (D.nike i).run b x = true} = shrink i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (D.nike_run i b t))
  rw [hkr, pre, rate]
  exact (shrink_preserving S root n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

include root in
theorem signed_step (i : Fin h) :
    D.prob S i.val - D.prob S (i.val+1) =
      diff (hkr (tapes S n h N) (D.nike i)) + diff (cpa (tapes S n h N) (D.se i)) := by
  rw [diff, diff, D.nike_law S root, D.nike_law S root, D.se_law, D.se_law,
    D.stage, D.stage, sub_add_sub_cancel]
  rfl

include root in
theorem signed :
    D.prob S 0 - D.prob S h =
      (∑ i, diff (hkr (tapes S n h N) (D.nike i))) +
      (∑ i, diff (cpa (tapes S n h N) (D.se i))) := by
  rw [← Finset.sum_range_sub' (D.prob S) h, ← Fin.sum_univ_eq_sum_range]
  simp only [D.signed_step S root, Finset.sum_add_distrib]

end Proofs.BeeKEM.Security.Flex.Delivery
