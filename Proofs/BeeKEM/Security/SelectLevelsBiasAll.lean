module

public import Proofs.BeeKEM.Security.SelectLevelsBiasBracket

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {R : Nat → Nat} {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (D : Budgeted q R) (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (small : Negligible S.honestError)
    {B : Paper.Wire S} (cheap : B.Fast)

include ph room ok small cheap

theorem flex_within (secure : B.Secure q reveal (flexSweep D pm S)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WithinBracket q R (fun r ↦ flexPending r hh S T) := by
  have core := secure.core ok D.queries cheap
  have zero := (flex_sweep_iff D pm).mp core none
  rw [flex_pending pm D.queries room ok ph small 0 zero]
  refine forall_congr' fun T ↦ ?_
  have near := flex_pending_close (hh := hh) pm D.queries room ok 0 zero T
  have control := flex_sweep_control (hh := hh) D pm room ok core T
  exact (near.iff_small.trans (window_iff q (flexPending 0 hh S T))).symm.trans
    (control.within_iff (flex_tail_succ hh S T))

theorem raw_within (secure : B.Secure q reveal (rawSweep D pm S))
    (extra : ∀ i A, RandomBits.Unary.Root S.S S.T q S.e (sweepRoot D pm S i A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WithinBracket q R (fun r ↦ rawPending r hh S A) := by
  have core := secure.core ok D.queries cheap
  have zero := (raw_sweep_iff D pm).mp core none
  rw [raw_pending pm D.queries room ok ph small 0 zero (extra none)]
  refine forall_congr' fun A ↦ ?_
  have near := raw_pending_close (hh := hh) pm D.queries room ok 0 zero (extra none) A
  have control := raw_sweep_control (hh := hh) D pm room ok core extra A
  exact (near.iff_small.trans (window_iff q (rawPending 0 hh S A))).symm.trans
    (control.within_iff (raw_tail_succ hh S A))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
