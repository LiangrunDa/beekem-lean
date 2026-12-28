module

public import Proofs.BeeKEM.Security.SelectLevelsNamesFrequent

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

open Attention (noEdit)

section

noncomputable def flexForms (pm : PolyBound m) (pq : PolyBound q) (hh : ∀ z, 0 < h z)
    (S : Setup P bits) (T : FlexCase P bits m q) (b : Nat × Nat) :=
  flexShapes pq S T (Shapes.chosen pm (flexLaw hh S T) T.d b)

theorem flex_forms_close (T : FlexCase P bits m q) (sparse : ActiveSparse S)
    (seen : Shapes.Frequent (flexLaw hh S T) T.d)
    (tests : ∀ b, Checks S q (flexForms pm pq hh S T b)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  obtain ⟨b,few⟩ := Shapes.frequent_iff.mp seen (a+2)
  exact flex_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (Shapes.plans T.d (Shapes.chosen pm (flexLaw hh S T) T.d b)) noEdit T (tests b)
    (Shapes.chosen_between pm _ _ _) ((flex_compares hh S T).down few)

end

section

noncomputable def rawForms (pm : PolyBound m) (pq : PolyBound q) (hh : ∀ z, 0 < h z)
    (S : Setup P bits) (A : RawCase P bits m q) (b : Nat × Nat) :=
  rawShapes pq S A (Shapes.chosen pm (rawLaw hh S A) A.d b)

noncomputable def formsRoot (pm : PolyBound m) (pq : PolyBound q) (hh : ∀ z, 0 < h z)
    (S : Setup P bits) (A : RawCase P bits m q) (b : Nat × Nat) :=
  shapesRoot pq S A (Shapes.chosen pm (rawLaw hh S A) A.d b)

theorem raw_forms_close (A : RawCase P bits m q) (sparse : ActiveSparse S)
    (seen : Shapes.Frequent (rawLaw hh S A) A.d)
    (tests : ∀ b, Checks S q (rawForms pm pq hh S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (formsRoot pm pq hh S A b)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  obtain ⟨b,few⟩ := Shapes.frequent_iff.mp seen (a+2)
  exact raw_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (Shapes.plans A.d (Shapes.chosen pm (rawLaw hh S A) A.d b)) noEdit A (tests b) (extra b)
    (Shapes.chosen_between pm _ _ _) ((raw_compares hh S A).down few)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
