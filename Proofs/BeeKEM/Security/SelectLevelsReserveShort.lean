module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTotal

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

namespace Forecast

open Lottery.Retry (mean)

open Finset

def Short (E : Menus m q) := PolyBound (fun z ↦ (E z).card)

def Entries (F : Rows m q) :=
  ∀ (w : Schedule q) (d : Plans m q),
    Negligible (fun z ↦ ENNReal.ofReal |F z (w.win z) (d z)|)

theorem Entries.sum {F : Rows m q} {E : Menus m q} (ok : Entries F) (small : Short E) :
    WindowSmall q (inside E F) := by
  apply Pinned.along
  intro w
  have largest (z : Nat) : ∃ d, ∀ j, |F z (w.win z) j| ≤ |F z (w.win z) d| := by
    obtain ⟨d,_,best⟩ := exists_max_image univ (fun j ↦ |F z (w.win z) j|) univ_nonempty
    exact ⟨d,fun j ↦ best j (mem_univ _)⟩
  choose d best using largest
  apply ((ok w d).mul_poly small).mono
  intro z
  have bound : |inside E F z (w.win z)| ≤ ((E z).card : ℝ) * |F z (w.win z) (d z)| := by
    calc
      _ ≤ ∑ j ∈ E z, |F z (w.win z) j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ E z, |F z (w.win z) (d z)| := sum_le_sum fun j _ ↦ best z j
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  simpa only [magnitude,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

theorem Entries.iff {F : Rows m q} {E : Menus m q} {x y : Amount}
    (ok : Entries F) (small : Short E) (cap : ∀ z k, x z k = x z (clipped q z k))
    (eq : ∀ z k, x z k - y z k = inside E F z k) :
    UniformSmall (magnitude x) ↔ WindowSmall q y := by
  have same : (fun z k ↦ x z k - inside E F z k) = y := by
    funext z k
    rw [← eq,sub_sub_cancel]
  rw [Shorter.gap_iff (ok.sum small) cap,same]

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
