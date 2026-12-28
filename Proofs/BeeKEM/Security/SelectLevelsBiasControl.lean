module

public import Proofs.BeeKEM.Security.SelectLevelsBiasSweep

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
    (D : Budgeted q R) (pm : PolyBound m)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
include room ok

theorem flex_sweep_control (secure : Paper.Menu.Core S q reveal (flexSweep D pm S))
    (T : FlexCase P bits m q) :
    TailClose.Control q (totalFlex hh S T.player) (flexTail hh S T) (flexLayer hh S T)
      (fun z ↦ R z+1) := by
  have all := (flex_sweep_iff D pm).mp secure
  refine TailClose.control_of_radii D.radii (flex_layer hh S T) (flex_tail_zero hh S T) ?_ ?_
  · rw [flex_tail_succ hh S T 0]
    exact flex_pending_close pm D.queries room ok 0 (all none) T
  intro j bounds
  simp only [flex_tail_succ]
  exact flex_bias_close (D.restrict j bounds) T room pm D.queries ok
    (Checks.of_core (all (some ⟨j,bounds⟩)) T)

theorem raw_sweep_control (secure : Paper.Menu.Core S q reveal (rawSweep D pm S))
    (extra : ∀ i A, RandomBits.Unary.Root S.S S.T q S.e (sweepRoot D pm S i A))
    (A : RawCase P bits m q) :
    TailClose.Control q (totalRaw m q h hh S A.player) (rawTail hh S A) (rawLayer hh S A)
      (fun z ↦ R z+1) := by
  have all := (raw_sweep_iff D pm).mp secure
  refine TailClose.control_of_radii D.radii (raw_layer hh S A) (raw_tail_zero hh S A) ?_ ?_
  · rw [raw_tail_succ hh S A 0]
    exact raw_pending_close pm D.queries room ok 0 (all none) (extra none) A
  intro j bounds
  simp only [raw_tail_succ]
  exact raw_bias_close (D.restrict j bounds) A room pm D.queries ok
    (Checks.of_core (all (some ⟨j,bounds⟩)) A) (extra (some ⟨j,bounds⟩) A)

variable {B : Paper.Wire S} (cheap : B.Fast)
include cheap

theorem flex_variation_wire (secure : B.Secure q reveal (flexSweep D pm S))
    (T : FlexCase P bits m q) :
    UniformSmall (fun z k ↦ ∑ r ∈ Finset.range (R z+1),
      magnitude (flexLayer hh S T r) z (clipped q z k)) :=
  (flex_sweep_control D pm room ok (secure.core ok D.queries cheap) T).variation

theorem raw_variation_wire (secure : B.Secure q reveal (rawSweep D pm S))
    (extra : ∀ i A, RandomBits.Unary.Root S.S S.T q S.e (sweepRoot D pm S i A))
    (A : RawCase P bits m q) :
    UniformSmall (fun z k ↦ ∑ r ∈ Finset.range (R z+1),
      magnitude (rawLayer hh S A r) z (clipped q z k)) :=
  (raw_sweep_control D pm room ok (secure.core ok D.queries cheap) extra A).variation

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
