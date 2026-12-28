module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceGroups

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

open Attention (missed noEdit plusLate)

omit pm pq room ok in
theorem catalog_between (C : References m q) (d : Target.Selectors m q) :
    BetweenEvents q (plusLate d (missed d C)) (C.pending noEdit d)
      (exceptFor (fun _ _ _ ↦ True)) := by
  intro z k pos le t run
  have eq := Attention.pending_iff C d z k pos le t run
  exact ⟨eq.mpr,fun yes ↦ .inl (eq.mp yes)⟩

variable (sparse : ActiveSparse S) (C : References m q)
include sparse

theorem flex_catalog_close (T : FlexCase P bits m q)
    (tests : Checks S q (flexNear (EditBudget.fixed pq 0) C noEdit S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (missed T.d C) z (clipped q z k)) := by
  have close := flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0) C noEdit
    T tests (catalog_between C T.d)
    (small_on (flex_mass_zero (p := fun _ _ _ ↦ True) hh S T (fun _ _ _ _ _ _ ↦ trivial)))
  refine close.mono fun z k pos ↦ ?_
  let j := clipped q z k
  have eq : flexEvent hh S T (plusLate T.d (missed T.d C)) z j =
      flexPair hh S T (missed T.d C) z j :=
    (flex_additive hh S T z j).2 _ _ fun _ yes ↦ Attention.disjoint (clipped_pos q z pos) yes.1
  change ENNReal.ofReal |totalFlex hh S T.player z k - flexPair hh S T (missed T.d C) z j| ≤ _
  rw [← eq]
  exact le_rfl

theorem raw_catalog_close (A : RawCase P bits m q)
    (tests : Checks S q (rawNear (EditBudget.fixed pq 0) C noEdit S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) C noEdit S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (missed A.d C) z (clipped q z k)) := by
  have close := raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0) C noEdit
    A tests extra (catalog_between C A.d)
    (small_on (raw_mass_zero (p := fun _ _ _ ↦ True) hh S A (fun _ _ _ _ _ _ ↦ trivial)))
  refine close.mono fun z k pos ↦ ?_
  let j := clipped q z k
  have eq : rawEvent hh S A (plusLate A.d (missed A.d C)) z j =
      rawPair hh S A (missed A.d C) z j :=
    (raw_additive hh S A z j).2 _ _ fun _ yes ↦ Attention.disjoint (clipped_pos q z pos) yes.1
  change ENNReal.ofReal |totalRaw m q h hh S A.player z k - rawPair hh S A (missed A.d C) z j| ≤ _
  rw [← eq]
  exact le_rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
