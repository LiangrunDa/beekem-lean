module

public import Proofs.BeeKEM.Security.PathBoundaryRaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Boundary

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {n h N : Nat}

namespace Source

variable (J : Source P W h N) (D : Raw.Delivery P W n h N)

def output (i : Fin h) : Wave.PublicProgram P n (Raw.Side P W n h N) :=
  fun y s ↦ if i.val < J.depth then D.publicTest i y (J.side s) else false

theorem output_run (i : Fin h) (live : i.val < J.depth)
    (b : Bool) (w : Root.Seed P n × Raw.Side P W n h N) :
    J.output D i (Root.display D.encode b w.1) w.2 =
      D.phase h (if b then i.val else i.val+1) (J.load (Raw.reseed i w)) := by
  rw [output,ite_eq_left live,reseed J i live]
  exact D.public_run i b (w.1,J.side w.2)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def outRate (i : Fin h) :=
  Wave.outputGame S.root D.encode (Raw.side S n h N) (J.output D i)

theorem output_idle (i : Fin h) (off : J.depth ≤ i.val) :
    diff (J.outRate D S i) = 0 := by
  simp [diff,outRate,Wave.outputGame,output,not_lt.mpr off]

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
include root

theorem output_eq (i : Fin h) (live : i.val < J.depth) (b : Bool) :
    J.outRate D S i b = J.rawRate D S h (if b then i.val else i.val+1) := by
  have mp : MeasurePreserving (Root.display D.encode b) (S.root.prod (uniform n))
      (Root.outputLaw S.root D.encode b) := ⟨measurable_of_countable _,rfl⟩
  let A := {x : Root.Output P n × Raw.Side P W n h N | J.output D i x.1 x.2 = true}
  let B := {x | D.phase h (if b then i.val else i.val+1) (J.load x) = true}
  have pre : Prod.map (Root.display D.encode b) id ⁻¹' A = Raw.reseed i ⁻¹' B := by
    ext u
    exact iff_of_eq (congrArg (· = true) (J.output_run D i live b u))
  have pass := (mp.prod (MeasurePreserving.id (Raw.side S n h N))).measureReal_preimage
    (Set.to_countable A).measurableSet.nullMeasurableSet
  rw [pre] at pass
  exact pass.symm.trans ((Raw.reseed_preserving S n N root i).measureReal_preimage
    (Set.to_countable B).measurableSet.nullMeasurableSet)

theorem raw_step (align : D.Aligned) (i : Fin h) (live : i.val < J.depth) :
    J.rawProb D S i.val - J.rawProb D S (i.val+1) =
      diff (hkr (Raw.tapes S n h N) (J.hk i (D.nike i))) +
      diff (cpa (Raw.tapes S n h N) (J.se i (D.se i))) + diff (J.outRate D S i) := by
  rw [← J.raw_path D S i live,diff,J.output_eq D S root i live,J.output_eq D S root i live]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [← J.isolate D S align]
  ring

theorem raw_signed (align : D.Aligned) :
    J.rawProb D S 0 - J.rawProb D S (min h J.depth) =
      (∑ i, diff (hkr (Raw.tapes S n h N) (J.hk i (D.nike i)))) +
      (∑ i, diff (cpa (Raw.tapes S n h N) (J.se i (D.se i)))) +
      (∑ i, diff (J.outRate D S i)) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine clip_sum _ _ _ (J.raw_step D S root align) fun i off ↦ ?_
  rw [J.hk_idle i _ _ off,J.se_idle i _ _ off,J.output_idle D S i off,add_zero,add_zero]

end Source

end Proofs.BeeKEM.Security.Batch.Path.Boundary
