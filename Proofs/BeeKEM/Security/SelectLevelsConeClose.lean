module

public import Proofs.BeeKEM.Security.SelectLevelsConeDirectory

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

open History (Label Decoder Resolves FrequentValues frequent)
open Attention (noEdit)

variable (f : Label m σ) (g : Decoder σ m q)

section

noncomputable def flexLabels (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (b : Nat) :=
  flexNear (EditBudget.fixed pq 0) (frequent (flexLaw hh S T) f g b) noEdit S T

theorem flex_labels_close (T : FlexCase P bits m q) (sparse : ActiveSparse S)
    (decode : Resolves T.d f g)
    (typical : FrequentValues q (flexLaw hh S T) (Attention.eligible T.d) f)
    (tests : ∀ b, Checks S q (flexLabels f g pq hh S T b)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  obtain ⟨b,few⟩ := typical (a+2)
  exact flex_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (frequent (flexLaw hh S T) f g b) noEdit T (tests b)
    (decode.between _ _) ((flex_compares hh S T).down few)

end

section

noncomputable def rawLabels (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  rawNear (EditBudget.fixed pq 0) (frequent (rawLaw hh S A) f g b) noEdit S A

noncomputable def labelsRoot (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  nearRoot (EditBudget.fixed pq 0) (frequent (rawLaw hh S A) f g b) noEdit S A

theorem raw_labels_close (A : RawCase P bits m q) (sparse : ActiveSparse S)
    (decode : Resolves A.d f g)
    (typical : FrequentValues q (rawLaw hh S A) (Attention.eligible A.d) f)
    (tests : ∀ b, Checks S q (rawLabels f g pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (labelsRoot f g pq hh S A b)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  obtain ⟨b,few⟩ := typical (a+2)
  exact raw_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (frequent (rawLaw hh S A) f g b) noEdit A (tests b) (extra b)
    (decode.between _ _) ((raw_compares hh S A).down few)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
