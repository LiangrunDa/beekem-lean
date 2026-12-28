module

public import Proofs.BeeKEM.PPT.Frontier.HeightGuardProject

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

section

variable {P : Suite} {n m q h : Nat} (K : Keys P) (e : P.SK ↪ Bits n)

theorem correct (hh : 0 < h) (x : Draw P m q h) (good : Covered K e hh x)
    (y : Nat → Bits n) (k : Nat) (w : Nat → Bool) (B : Player P n m)
    (queries : Game.QueryBound B (q+1)) :
    let D := generate m q h hh K e
    (D.controller.final B k w (x,y)).Correct ∧
      (D.controller.source.game.run B k w (x,y)).autoWin = false := by
  intro D
  have roots : (D.publicInputs x).OpenMulti k B (Range.Located D x) (fun _ _ ↦ True) :=
    Range.open_roots (s := (none,∅)) (fun _ eq ↦ nomatch eq)
  apply D.open_correct k (x,y) w (roots.bounded queries)
  rintro p ⟨⟨pf,height,src⟩,bound⟩
  apply Correct.plan_ok pf
  exact good p src (height.trans (Nat.clog_mono_right 2 (by omega))) bound

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]

theorem exception (S : Sources P Unit)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (consistent : Two.Consistent S K) (hh : 0 < h) (room : Nat.clog 2 (q+2) ≤ h) :
    draws S m q h {x | ¬ Covered K e hh x} ≤
      (((q+1) * Nat.clog 2 (q+2) * Wide.count m q (Nat.clog 2 (q+2)) : Nat) : ℝ≥0∞) *
        Oracle.RandomBits.RoundTrip.actualError S := by
  have pos : 0 < Nat.clog 2 (q+2) := Nat.clog_pos (by decide) (by omega)
  induction h,room using Nat.le_induction with
  | base =>
    refine le_trans (measure_mono_ae ?_) (Oracle.RandomBits.RoundTrip.bad
      (Oracle.RandomBits.RoundTrip.marginal independent) m q _)
    exact (Wide.valid _ _ _ _ consistent).mono fun x v bad good ↦
      bad (of_good K e hh x le_rfl v good)
  | succ h le ih =>
    have ph := pos.trans_le le
    have proj := Height.preserving S independent m q h
    let bad := {x : Draw P m q h | ¬ Covered K e ph x}
    refine (measure_mono (s := {x : Draw P m q (h+1) | ¬ Covered K e hh x})
      (t := Height.project ⁻¹' bad)
      (fun {x} fail ok ↦ fail (lift K e ph x le ok))).trans ?_
    refine (Measure.le_map_apply proj.measurable.aemeasurable _).trans ?_
    rw [proj.map_eq]
    exact ih ph

end

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem works (z : Nat) (x : Draw (P z) (m z) (q z) (h z))
    (good : Covered (S.K z) (S.e z) (hh z) x) : S.Works m q h hh z x := by
  intro y k w B limit
  let D := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have ok := correct (S.K z) (S.e z) (hh z) x good y k w
  refine ⟨ok B limit,fun f ↦ ?_⟩
  rw [Data.adapt_final,Data.adapt_run]
  exact ok _ (D.adapt_bound f k x w limit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem simultaneous (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError) :
    Negligible (fun z ↦ draws (S.S z) (m z) (q z) (h z) {x | ¬ S.Works m q h hh z x}) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have depth := (pq.add (PolyBound.const 2)).clog_two
  refine (small.mul_poly (Correct.factor_poly pm pq depth)).mono fun z ↦ ?_
  rw [S.honest_eq]
  refine le_trans (measure_mono ?_) (exception (S.K z) (S.e z) (S.S z)
    (S.independent z) (S.consistent z) (hh z) (room z))
  exact fun {x} fail ok ↦ fail (works S hh z x ok)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard
