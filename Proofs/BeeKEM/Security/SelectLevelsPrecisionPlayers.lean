module

public import Proofs.BeeKEM.Security.SelectLevelsPrecisionAccuracy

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

abbrev flexApprox (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :=
  Approximate bits T.d (flexMass hh S T)

section
variable (T : FlexCase P bits m q) (cover : flexApprox hh S T)

noncomputable def flexPrecision (pm : PolyBound m) (pq : PolyBound q) (a : Nat) :=
  flexNear (EditBudget.fixed pq 0) ((cover a).refs pm pq) (.full (fun _ ↦ 1)) S T

theorem flex_approx_close (sparse : ActiveSparse S)
    (tests : ∀ a, Checks S q (flexPrecision T cover pm pq a)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  exact flex_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    ((cover (a+2)).refs pm pq) (.full (fun _ ↦ 1)) T (tests (a+2))
    ((cover (a+2)).between pm pq) (cover (a+2)).few

end

abbrev rawApprox (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :=
  Approximate bits A.d (rawMass hh S A)

section
variable (A : RawCase P bits m q) (cover : rawApprox hh S A)

noncomputable def rawPrecision (pm : PolyBound m) (pq : PolyBound q) (a : Nat) :=
  rawNear (EditBudget.fixed pq 0) ((cover a).refs pm pq) (.full (fun _ ↦ 1)) S A

noncomputable def precisionRoot (pm : PolyBound m) (pq : PolyBound q) (a : Nat) :=
  nearRoot (EditBudget.fixed pq 0) ((cover a).refs pm pq) (.full (fun _ ↦ 1)) S A

theorem raw_approx_close (sparse : ActiveSparse S)
    (tests : ∀ a, Checks S q (rawPrecision A cover pm pq a))
    (extra : ∀ a, RandomBits.Unary.Root S.S S.T q S.e (precisionRoot A cover pm pq a)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  exact raw_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    ((cover (a+2)).refs pm pq) (.full (fun _ ↦ 1)) A (tests (a+2)) (extra (a+2))
    ((cover (a+2)).between pm pq) (cover (a+2)).few

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
