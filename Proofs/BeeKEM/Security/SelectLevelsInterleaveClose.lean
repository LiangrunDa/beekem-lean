module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveCases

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

noncomputable def flexPanelMenu (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) {p : PublicEvent m}
    (pass : Panels.Flexible q (flexPanelRate hh S T p)) (a : Nat) :=
  flexNear (EditBudget.fixed pq 0) (Panels.books (flexLaw hh S T) T.d p pass a) noEdit S T

theorem flex_panel_close (T : FlexCase P bits m q) {p : PublicEvent m}
    (legal : Panels.Legal T.d p) (sub : ∀ z k t, Attention.eligible T.d z k t → p z k t)
    (pass : Panels.Flexible q (flexPanelRate hh S T p)) (sparse : ActiveSparse S)
    (tests : ∀ a, Checks S q (flexPanelMenu pq hh S T pass a)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  have few := (flex_calibrated hh S T legal).loss pass (a+2)
  exact flex_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (Panels.books (flexLaw hh S T) T.d p pass (a+2)) noEdit T (tests _)
    (Panels.between _ sub) ((flex_compares hh S T).down few)

omit ok in
theorem flex_panel_late (T : FlexCase P bits m q)
    (pass : Panels.Flexible q (flexPanelRate hh S T (Panels.screened T.d)))
    (sparse : ActiveSparse S) :
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_of_on T ((Panels.late_sub T.d).flex_on pm pq room sparse T
    ((flex_panels_split hh S T).mp pass).2)

noncomputable def rawPanelMenu (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) {p : PublicEvent m}
    (pass : Panels.Flexible q (rawPanelRate hh S A p)) (a : Nat) :=
  rawNear (EditBudget.fixed pq 0) (Panels.books (rawLaw hh S A) A.d p pass a) noEdit S A

noncomputable def panelRoot (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) {p : PublicEvent m}
    (pass : Panels.Flexible q (rawPanelRate hh S A p)) (a : Nat) :=
  nearRoot (EditBudget.fixed pq 0) (Panels.books (rawLaw hh S A) A.d p pass a) noEdit S A

theorem raw_panel_close (A : RawCase P bits m q) {p : PublicEvent m}
    (legal : Panels.Legal A.d p) (sub : ∀ z k t, Attention.eligible A.d z k t → p z k t)
    (pass : Panels.Flexible q (rawPanelRate hh S A p)) (sparse : ActiveSparse S)
    (tests : ∀ a, Checks S q (rawPanelMenu pq hh S A pass a))
    (extra : ∀ a, RandomBits.Unary.Root S.S S.T q S.e (panelRoot pq hh S A pass a)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) := by
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  have few := (raw_calibrated hh S A legal).loss pass (a+2)
  exact raw_active_accuracy pm pq room sparse ok (EditBudget.fixed pq 0)
    (Panels.books (rawLaw hh S A) A.d p pass (a+2)) noEdit A (tests _) (extra _)
    (Panels.between _ sub) ((raw_compares hh S A).down few)

omit ok in
theorem raw_panel_late (A : RawCase P bits m q)
    (pass : Panels.Flexible q (rawPanelRate hh S A (Panels.screened A.d)))
    (sparse : ActiveSparse S) :
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_of_on A ((Panels.late_sub A.d).raw_on pm pq room sparse A
    ((raw_panels_split hh S A).mp pass).2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
