module

public import Proofs.BeeKEM.Security.SelectLevelsSpotCommon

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

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

open Concentration (Weights)

variable {X : Type} {n : Nat} {F : (X → Prop) → ℝ} {μ : Weights X}

def Dominated (F : (X → Prop) → ℝ) (μ : Weights X) :=
  Additive F ∧ ∀ p, ENNReal.ofReal |F p| ≤ μ.value p

theorem Dominated.bound (ok : Dominated F μ) (p : X → Prop) (part : X → Fin n) :
    ENNReal.ofReal |(∑ j, |F (fun t ↦ p t ∧ part t = j)|)| ≤ μ.value p := by
  let g := fun j ↦ F (fun t ↦ p t ∧ part t = j)
  have eq := ok.1.variation p part
  rw [eq,μ.split p (fun t ↦ sign g (part t) = true)]
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ok.2 _) ((ok.2 _).trans (μ.mono ?_))))
  exact fun t h ↦ ⟨h.1,fun yes ↦ Bool.false_ne_true (h.2.symm.trans yes)⟩

theorem Additive.remove (ok : Additive F) {p r : X → Prop} (sub : ∀ t, r t → p t) :
    F p - F r = F (fun t ↦ p t ∧ ¬r t) := by
  have same : F (fun t ↦ (p t ∧ ¬r t) ∨ r t) = F p := by
    congr 1
    funext t
    apply propext
    exact ⟨fun h ↦ h.elim And.left (sub t),fun yes ↦
      or_iff_not_imp_right.mpr fun no ↦ ⟨yes,no⟩⟩
  rw [ok.2 _ _ (fun _ yes no ↦ no.2 yes)] at same
  exact sub_eq_iff_eq_add.mpr same.symm

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
