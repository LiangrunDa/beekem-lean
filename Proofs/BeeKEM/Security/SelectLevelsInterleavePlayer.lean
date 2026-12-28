module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveClose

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

section
variable (T : FlexCase P bits m q)

theorem flex_panel_player_iff {p : PublicEvent m} (legal : Panels.Legal T.d p)
    (sub : ∀ z k t, Attention.eligible T.d z k t → p z k t)
    (pass : Panels.Flexible q (flexPanelRate hh S T p))
    (secure : WithRegistration S q reveal (flexPanelMenu pq hh S T pass)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := flex_panel_close pm pq room ok T legal sub pass sparse (Checks.of_core core)
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_panel_player
    (pass : Panels.Flexible q (flexPanelRate hh S T (Panels.screened T.d)))
    (secure : WithRegistration S q reveal (flexPanelMenu pq hh S T pass)) :
    UniformSmall (flexKI S hh T.player) :=
  (flex_panel_player_iff pm pq room ok T (Panels.screened_legal _)
    (Panels.screened_sub _) pass secure).mpr
      (flex_panel_late pm pq room T pass ((withRegistration_iff ok.bits).mp secure).2)

end

section
variable (A : RawCase P bits m q)

theorem raw_panel_player_iff {p : PublicEvent m} (legal : Panels.Legal A.d p)
    (sub : ∀ z k t, Attention.eligible A.d z k t → p z k t)
    (pass : Panels.Flexible q (rawPanelRate hh S A p))
    (secure : WithRegistration S q reveal (rawPanelMenu pq hh S A pass))
    (extra : ∀ a, RandomBits.Unary.Root S.S S.T q S.e (panelRoot pq hh S A pass a)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have close := raw_panel_close pm pq room ok A legal sub pass sparse (Checks.of_core core) extra
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_panel_player
    (pass : Panels.Flexible q (rawPanelRate hh S A (Panels.screened A.d)))
    (secure : WithRegistration S q reveal (rawPanelMenu pq hh S A pass))
    (extra : ∀ a, RandomBits.Unary.Root S.S S.T q S.e (panelRoot pq hh S A pass a)) :
    UniformSmall (rawKI S hh A.player q) :=
  (raw_panel_player_iff pm pq room ok A (Panels.screened_legal _)
    (Panels.screened_sub _) pass secure extra).mpr
      (raw_panel_late pm pq room A pass ((withRegistration_iff ok.bits).mp secure).2)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
