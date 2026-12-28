module

public import Proofs.BeeKEM.Security.SelectLevelsShareThreshold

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

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}
variable {G : Grouping m q} {u : Spot.Test m q} {F : Spot.Score m}

theorem total_le (dom : ∀ z k, Spot.Dominated (F z k) (W z k))
    (d : Target.Selectors m q) (p : PublicEvent m) (G : Grouping m q)
    (R : Nat → Nat) (z k : Nat) :
    magnitude (total W d (Spot.portion d p) G F) z k ≤
      magnitude (total W d (taken W d p R) G F) z k + (W z k).value (rest W d p R z k) := by
  rw [split W d p R]
  unfold magnitude total
  rw [abs_of_nonneg (nonneg ..),abs_of_nonneg (nonneg ..)]
  apply (ENNReal.ofReal_le_ofReal (combine (dom z k).1 _ (fun _ ↦ apart))).trans
  apply ENNReal.ofReal_add_le.trans
  refine add_le_add le_rfl ?_
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (bounded (dom z k) _ _)

theorem Controlled.full (ok : Controlled W d p G F)
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k)) (yes : Paired W d p) :
    WindowSmall q (total W d (Spot.portion d p) G F) := by
  obtain ⟨R,_,few,early⟩ := ok.cut
  have small := yes (rest W d p R) (fun _ _ _ h ↦ ⟨h.1,h.2.1⟩) few
  exact (window_iff q _).mp ((((window_iff q _).mpr early).add small).mono
    fun z k _ ↦ total_le dom d p G R z _)

theorem Controlled.all (ok : Controlled W d (fun _ _ _ ↦ True) G F)
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k)) (yes : Detectable W d) :
    WindowSmall q (total W d (Attention.eligible d) G F) := by
  rw [← Spot.portion_all d]
  exact ok.full dom (focus_iff.mp (yes.focus _))

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
