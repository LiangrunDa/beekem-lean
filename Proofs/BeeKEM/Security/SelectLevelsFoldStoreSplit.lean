module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

structure Split (d : Target.Selectors m q) where
  G : Grouping m q
  accept : Spot.Test m q
  table : ∀ z, Fin (G.size z) → Instant.Rule (User (m z))
  sound : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Timing.Actual t.dag t.log →
    (EndFilter.accept (accept.run z k) t).guess = true →
    Screen.Accept k (d z).2.2.1.val t ∧
      Storage.Fits (table z (Spot.label d G z k (Public.visible t))) k (d z).2.2.1 t

namespace Split

variable {d : Target.Selectors m q} (B : Split d)

theorem guarded (j : Pinned.Choice B.G) :
    Guarded d (fun z ↦ B.table z (j z)) (Pinned.cell d B.G B.accept j) := by
  intro z k pos le t log yes
  simp only [EndFilter.accept,Pinned.cell,Spot.byLabel,Bool.and_eq_true,
    Spot.testGroup_iff,decide_eq_true_eq] at yes
  have good := B.sound z k pos le _ log (Bool.and_eq_true_iff.mpr ⟨yes.1,yes.2.1⟩)
  rwa [yes.2.2] at good

open Finset in
theorem peak_cell (F : Score m) (add : ∀ z k, Additive (F z k)) :
    ∃ (w : Schedule q) (j : Pinned.Choice B.G), ∀ z k, 1 ≤ k →
      ENNReal.ofReal |F z (clipped q z k) (event B.accept z (clipped q z k))| ≤
        (B.G.size z : ℝ≥0∞) * ENNReal.ofReal
          |F z (w.win z) (event (Pinned.cell d B.G B.accept j) z (w.win z))| := by
  obtain ⟨w,high⟩ := peak q (fun z k ↦ ENNReal.ofReal |F z k (event B.accept z k)|)
  obtain ⟨j,top⟩ := Pinned.largest d B.G (event B.accept) F w
  refine ⟨w,j,fun z k hk ↦ (high z k hk).trans ?_⟩
  have eq : F z (w.win z) (event B.accept z (w.win z)) =
      ∑ a, component d (event B.accept) B.G F z (w.win z) a := by
    simpa only [mem_univ,and_true,component] using
      (add z (w.win z)).cells (event B.accept z (w.win z)) (Spot.label d B.G z (w.win z)) univ
  rw [eq,Pinned.event_cell]
  have bound := (abs_sum_le_sum_abs _ _).trans (top z)
  simpa only [component,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

def factor (z : Nat) := B.G.size z * loss m (expanded m q) z

theorem factor_poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound B.factor :=
  B.G.poly.mul (loss_poly pm (Forecast.poly pm pq))

end Split

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
