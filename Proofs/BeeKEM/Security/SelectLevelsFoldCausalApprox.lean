module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCausalMass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Registration

namespace Rules

def Approx (bits : Nat → Nat) (d : Target.Selectors m q)
    (mass : PublicEvent m → Nat → Nat → ℝ≥0∞) (R : Nat → Rules m q) :=
  ∀ a : Nat, AccurateOn bits (a+1) (mass ((R a).gap d (Slice.clear d)))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S) (R : Nat → Rules m q)
include room ok sparse

section
variable (T : FlexCase P bits m q)
    (sec : ∀ a, Checks S q ((R a).flex (Spot.always m q) pm pq S T))
include sec

theorem flex_signed (few : ∀ a, Accuracy (a+1) (magnitude fun z k ↦
    flexEvent hh S T ((R a).gap T.d (Slice.clear T.d)) z (clipped q z k))) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  apply accurate_close ((R a).flex_gap pm pq room ok sparse T (sec a))
  simpa only [flexPair,add_sub_cancel_left] using few a

theorem flex_approx (few : Approx bits T.d (flexMass hh S T) R) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) :=
  flex_signed pm pq room ok sparse R T sec (fun a ↦ flex_accurate T (few a))

end

section
variable (A : RawCase P bits m q)
    (sec : ∀ a, Checks S q ((R a).raw (Spot.always m q) pm pq S A))
    (out : ∀ a, RandomBits.Unary.Root S.S S.T q S.e
      ((R a).root (Spot.always m q) pm pq S A))
include sec out

theorem raw_signed (few : ∀ a, Accuracy (a+1) (magnitude fun z k ↦
    rawEvent hh S A ((R a).gap A.d (Slice.clear A.d)) z (clipped q z k))) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  apply UniformSmall.iff_accuracy.mpr
  intro a
  apply accurate_close ((R a).raw_gap pm pq room ok sparse A (sec a) (out a))
  simpa only [rawPair,add_sub_cancel_left] using few a

theorem raw_approx (few : Approx bits A.d (rawMass hh S A) R) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) :=
  raw_signed pm pq room ok sparse R A sec out (fun a ↦ raw_accurate A (few a))

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
