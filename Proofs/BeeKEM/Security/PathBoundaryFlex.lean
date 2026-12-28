module

public import Proofs.BeeKEM.Security.PathBoundaryProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Boundary

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {n h N : Nat}

namespace Source

variable (J : Source P W h N) (D : Flex.Delivery P W n h N)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def flexProb (c : Nat) :=
  (Flex.samples S n h N).real {w | D.run c (J.load w) = true}

noncomputable def flexRate (i : Fin h) (key msg : Bool) :=
  (Flex.tapes S n h N N).real {t | D.evaluate i key msg (J.trial t) = true}

theorem flex_se (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    cpa (Flex.tapes S n h N) (J.se i (D.se i)) b = J.flexRate D S i false b := by
  unfold cpa flexRate
  refine congrArg (Flex.tapes S n h N N).real ?_
  ext t
  exact iff_of_eq (congrArg (· = true) (J.se_run i (D.se i) live b t))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem flex_stage (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    J.flexRate D S i b b = J.flexProb D S (Flex.cut i b) := by
  let E := {w | D.run (Flex.cut i b) (J.load w) = true}
  have pre : {t | D.evaluate i b b (J.trial t) = true} = Flex.refresh i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) ((D.evaluate_eq i b (J.trial t)).trans
      (congrArg (D.run _) (flex_refresh J i live t))))
  rw [flexRate,pre]
  exact (Flex.refresh_preserving S n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

variable (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
include root

theorem flex_hk (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    hkr (Flex.tapes S n h N) (J.hk i (D.nike i)) b = J.flexRate D S i b true := by
  let E := {t | D.evaluate i b true (J.trial t) = true}
  have pre : {t : Flex.Extended P W n h N | (J.hk i (D.nike i)).run b t = true} =
      Flex.shrink i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true)
      ((J.hk_run i (D.nike i) live b t).trans (D.nike_run i b (J.trial t))))
  refine (congrArg (Flex.tapes S n h N (N+1)).real pre).trans ?_
  exact (Flex.shrink_preserving S root n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem flex_step (i : Fin h) (live : i.val < J.depth) :
    J.flexProb D S i.val - J.flexProb D S (i.val+1) =
      diff (hkr (Flex.tapes S n h N) (J.hk i (D.nike i))) +
      diff (cpa (Flex.tapes S n h N) (J.se i (D.se i))) := by
  rw [diff,diff,J.flex_hk D S root i live,J.flex_hk D S root i live,
    J.flex_se D S i live,J.flex_se D S i live,J.flex_stage D S i live,
    J.flex_stage D S i live,sub_add_sub_cancel]
  rfl

theorem flex_signed :
    J.flexProb D S 0 - J.flexProb D S (min h J.depth) =
      (∑ i, diff (hkr (Flex.tapes S n h N) (J.hk i (D.nike i)))) +
      (∑ i, diff (cpa (Flex.tapes S n h N) (J.se i (D.se i)))) := by
  rw [← Finset.sum_add_distrib]
  refine clip_sum _ _ _ (J.flex_step D S root) fun i off ↦ ?_
  rw [J.hk_idle i _ _ off,J.se_idle i _ _ off,add_zero]

end Source

end Proofs.BeeKEM.Security.Batch.Path.Boundary
