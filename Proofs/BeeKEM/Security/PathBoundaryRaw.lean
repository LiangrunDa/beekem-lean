module

public import Proofs.BeeKEM.Security.PathBoundaryProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Boundary

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {n h N : Nat}

namespace Source

variable (J : Source P W h N) (D : Raw.Delivery P W n h N)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def rawProb (c : Nat) :=
  (Raw.samples S n h N).real {w | D.run c (J.load w) = true}

noncomputable def rawRate (c k : Nat) :=
  (Raw.samples S n h N).real {w | D.phase c k (J.load w) = true}

noncomputable def rawMid (i : Fin h) (key msg : Bool) :=
  (Raw.tapes S n h N N).real {t | (D.context i).accept key msg (J.trial t) = true}

theorem raw_hk (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    hkr (Raw.tapes S n h N) (J.hk i (D.nike i)) b = J.rawMid D S i b true := by
  unfold hkr rawMid
  refine congrArg (Raw.tapes S n h N N).real ?_
  ext t
  exact iff_of_eq (congrArg (· = true) (J.hk_run i (D.nike i) live b t))

theorem raw_se (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    cpa (Raw.tapes S n h N) (J.se i (D.se i)) b = J.rawMid D S i false b := by
  unfold cpa rawMid
  refine congrArg (Raw.tapes S n h N N).real ?_
  ext t
  exact iff_of_eq (congrArg (· = true) (J.se_run i (D.se i) live b t))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem raw_stage (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    J.rawMid D S i b b = J.rawRate D S (if b then i.val else i.val+1) (i.val+1) := by
  let E := {w | D.phase (if b then i.val else i.val+1) (i.val+1) (J.load w) = true}
  have pre : {t : Raw.Tape P W n h N | (D.context i).accept b b (J.trial t) = true} =
      Raw.refresh i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) ((D.context_eq i b (J.trial t)).trans
      (congrArg (D.phase _ _) (raw_refresh J i live t))))
  refine (congrArg (Raw.tapes S n h N N).real pre).trans ?_
  exact (Raw.refresh_preserving S n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem raw_path (i : Fin h) (live : i.val < J.depth) :
    J.rawRate D S i.val (i.val+1) - J.rawProb D S (i.val+1) =
      diff (hkr (Raw.tapes S n h N) (J.hk i (D.nike i))) +
      diff (cpa (Raw.tapes S n h N) (J.se i (D.se i))) := by
  rw [diff,diff,J.raw_hk D S i live,J.raw_hk D S i live,J.raw_se D S i live,
    J.raw_se D S i live,J.raw_stage D S i live,J.raw_stage D S i live,sub_add_sub_cancel]
  rfl

theorem isolate (align : D.Aligned) (i : Fin h) :
    J.rawProb D S i.val - J.rawRate D S i.val (i.val+1) =
      J.rawRate D S h i.val - J.rawRate D S h (i.val+1) := by
  unfold rawProb rawRate
  apply Raw.aligned_difference
  intro w
  let x := J.load (w : Raw.Sample P W n h N)
  exact align i x.1.2 x.1.1.1.2 (D.versions i.val x) (D.versions h x)
    (D.values i.val (Raw.hide x)) (D.values (i.val+1) (Raw.hide x))
    (fun j ↦ (D.focus i.val x j).trans (D.focus h x j).symm)
    (D.prior i x) (D.off i (Raw.hide x))

end Source

end Proofs.BeeKEM.Security.Batch.Path.Boundary
