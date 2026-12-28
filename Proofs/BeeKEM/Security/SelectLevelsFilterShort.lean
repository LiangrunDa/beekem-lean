module

public import Proofs.BeeKEM.Security.SelectLevelsFilterTotal
public import Proofs.BeeKEM.Security.SelectLevelsFilterBound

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

open Finset

def Entries (F : Rows q L) :=
  ∀ (w : Schedule q) (d : Indices q L),
    Negligible (fun z ↦ ENNReal.ofReal |F z (w.win z) (d z)|)

variable (pq : PolyBound q) (pL : PolyBound L) (pos : ∀ z, 0 < L z)
include pq pL pos

theorem total {F : Rows q L} (ok : Entries F) : WindowSmall q (inside F) := by
  apply Pinned.along
  intro w
  have largest (z : Nat) : ∃ d, ∀ j, |F z (w.win z) j| ≤ |F z (w.win z) d| := by
    have : Nonempty (Fin (FilterBook.count (q z) (L z))) :=
      ⟨⟨0,FilterBook.count_pos (q z) (pos z)⟩⟩
    obtain ⟨d,_,best⟩ := exists_max_image univ (fun j ↦ |F z (w.win z) j|) univ_nonempty
    exact ⟨d,fun j ↦ best j (mem_univ _)⟩
  choose d best using largest
  apply ((ok w d).mul_poly (FilterBook.count_poly pq pL)).mono
  intro z
  have bound : |inside F z (w.win z)| ≤ (FilterBook.count (q z) (L z) : ℝ) *
      |F z (w.win z) (d z)| := by
    calc
      _ ≤ ∑ j, |F z (w.win z) j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (FilterBook.count (q z) (L z)), |F z (w.win z) (d z)| :=
        sum_le_sum fun j _ ↦ best z j
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

theorem Entries.iff {F : Rows q L} {x y : Amount}
    (ok : Entries F) (cap : ∀ z k, x z k = x z (clipped q z k))
    (eq : ∀ z k, x z k - y z k = inside F z k) :
    UniformSmall (magnitude x) ↔ WindowSmall q y := by
  have same : (fun z k ↦ x z k - inside F z k) = y := by
    funext z k
    rw [← eq,sub_sub_cancel]
  rw [Shorter.gap_iff (total pq pL pos ok) cap,same]

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
