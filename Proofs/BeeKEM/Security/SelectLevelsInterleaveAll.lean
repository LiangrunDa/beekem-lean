module

public import Proofs.BeeKEM.Security.SelectLevelsInterleavePlayer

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

omit room ok in
theorem panel_trials_poly (a : Nat) (pl : PolyBound L) :
    PolyBound fun z ↦ Empirical.trials (m z) (q z) (height q z) (z^a) (L z) := by
  have pa : PolyBound fun z ↦ z^a := ⟨a,0,fun _ _ ↦ le_rfl⟩
  have w := (Admission.bits_poly pm pq (poly_height pq)).mul pl
  exact ((PolyBound.const 4).mul ((PolyBound.const 2).mul pa)).mul (w.add (PolyBound.const 1))

section
variable (pass : ∀ T : FlexCase P bits m q, Panels.Flexible q (flexPanelRate hh S T (Attention.eligible T.d)))
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexPanelMenu pq hh S x.1 (pass x.1) x.2))
include pass secure

theorem flex_panels_test_iff :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦ ?_
  exact flex_panel_close pm pq room ok T (Panels.eligible_legal _) (fun _ _ _ h ↦ h)
    (pass T) sparse (fun a ↦ Checks.of_core core (T,a))

include ph small in
theorem flex_panels_all_iff :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_panels_test_iff pm pq room ok pass secure)

end

section
variable (pass : ∀ T : FlexCase P bits m q, Panels.Flexible q (flexPanelRate hh S T (Panels.screened T.d)))
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexPanelMenu pq hh S x.1 (pass x.1) x.2))
include pass secure

theorem flex_panels_test :
    Target.FlexTest hh S m q := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  apply (flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) ?_).mpr
  · exact fun T ↦ flex_panel_late pm pq room T (pass T) sparse
  intro T
  exact flex_panel_close pm pq room ok T (Panels.screened_legal _) (Panels.screened_sub _)
    (pass T) sparse (fun a ↦ Checks.of_core core (T,a))

include ph small in
theorem flex_panels :
    FlexAll hh S m q :=
  (Target.flex_all pm ok.bits pq ph room small).mpr
    (flex_panels_test pm pq room ok pass secure)

end

section
variable (pass : ∀ A : RawCase P bits m q, Panels.Flexible q (rawPanelRate hh S A (Attention.eligible A.d)))
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawPanelMenu pq hh S x.1 (pass x.1) x.2))
    (extra : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e (panelRoot pq hh S A (pass A) a))
include pass secure extra

theorem raw_panels_test_iff :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦ ?_
  exact raw_panel_close pm pq room ok A (Panels.eligible_legal _) (fun _ _ _ h ↦ h)
    (pass A) sparse (fun a ↦ Checks.of_core core (A,a)) (extra A)

include ph small in
theorem raw_panels_all_iff :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_panels_test_iff pm pq room ok pass secure extra)

end

section
variable (pass : ∀ A : RawCase P bits m q, Panels.Flexible q (rawPanelRate hh S A (Panels.screened A.d)))
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawPanelMenu pq hh S x.1 (pass x.1) x.2))
    (extra : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e (panelRoot pq hh S A (pass A) a))
include pass secure extra

theorem raw_panels_test :
    Target.RawTest hh S m q := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  apply (raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) ?_).mpr
  · exact fun A ↦ raw_panel_late pm pq room A (pass A) sparse
  intro A
  exact raw_panel_close pm pq room ok A (Panels.screened_legal _) (Panels.screened_sub _)
    (pass A) sparse (fun a ↦ Checks.of_core core (A,a)) (extra A)

include ph small in
theorem raw_panels :
    RawAll hh S m q :=
  (Target.raw_all pm ok.bits pq ph room small).mpr
    (raw_panels_test pm pq room ok pass secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
