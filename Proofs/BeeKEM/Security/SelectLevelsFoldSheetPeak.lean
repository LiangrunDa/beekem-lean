module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetReduce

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

open Finset

theorem peak {α : Type} [LinearOrder α] (q : Nat → Nat) (G : Nat → Nat → α) :
    ∃ w : Schedule q, ∀ z k, 1 ≤ k → G z (clipped q z k) ≤ G z (w.win z) := by
  have high (z : Nat) := exists_max_image (Icc 1 (q z+2)) (G z)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  choose w inRange best using high
  exact ⟨⟨w,fun z ↦ (mem_Icc.mp (inRange z)).1,fun z ↦ (mem_Icc.mp (inRange z)).2⟩,
    fun z k pos ↦ best z _ (mem_Icc.mpr ⟨clipped_pos q z pos,clipped_le q z k⟩)⟩

noncomputable def fee (q L : Nat → Nat) (z : Nat) := FilterBook.count (q z) (L z)

theorem table_peak (F : Separation.Rows q L) (pos : ∀ z, 0 < L z) :
    ∃ (w : Schedule q) (d : Indices q L), ∀ z k, 1 ≤ k →
      magnitude (inside F) z (clipped q z k) ≤
        (fee q L z : ℝ≥0∞) * ENNReal.ofReal |F z (w.win z) (d z)| := by
  obtain ⟨w,high⟩ := peak q (magnitude (inside F))
  have largest (z : Nat) : ∃ d, ∀ a, |F z (w.win z) a| ≤ |F z (w.win z) d| := by
    have : Nonempty (Fin (FilterBook.count (q z) (L z))) :=
      ⟨⟨0,FilterBook.count_pos (q z) (pos z)⟩⟩
    obtain ⟨d,_,best⟩ := exists_max_image univ (fun a ↦ |F z (w.win z) a|) univ_nonempty
    exact ⟨d,fun a ↦ best a (mem_univ _)⟩
  choose d best using largest
  refine ⟨w,d,fun z k hk ↦ (high z k hk).trans ?_⟩
  have bound : |inside F z (w.win z)| ≤ (fee q L z : ℝ) * |F z (w.win z) (d z)| := by
    calc
      _ ≤ ∑ a, |F z (w.win z) a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin (fee q L z), |F z (w.win z) (d z)| :=
        sum_le_sum fun a _ ↦ best z a
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

noncomputable def charge (m q L : Nat → Nat) (z : Nat) :=
  fee q L z * loss m (expanded m q) z

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) :
    PolyBound (charge m q L) :=
  (FilterBook.count_poly pq pL).mul (loss_poly pm (Forecast.poly pm pq))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
