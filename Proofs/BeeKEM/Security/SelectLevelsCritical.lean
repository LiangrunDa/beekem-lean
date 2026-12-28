module

public import Proofs.BeeKEM.Security.SelectLevelsMarginal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

local notation "W" => Advice.width m h L i
local notation "μ" => law (draws S m q h) (uniform n)
local notation "Y" => survey part hh K e f k A i S

local notation "C" => marginal part hh K e f k A i S
local notation "loss" => worst part hh K e f k A i S

noncomputable def critical : ℝ≥0∞ := ⨅ a, loss a

theorem attained : ∃ a, loss a = critical part hh K e f k A i S := by
  obtain ⟨a,_,best⟩ := Finset.exists_min_image Finset.univ (loss) Finset.univ_nonempty
  exact ⟨a, le_antisymm (le_iInf fun u ↦ best u (Finset.mem_univ _)) (iInf_le _ a)⟩

theorem worst_iff (a : Bits W) (δ : ℝ≥0∞) :
    loss a ≤ δ ↔ ∀ r, (C r δ).Fits ((install part h i a).profile r) := by
  rw [worst,iSup_le_iff]
  constructor
  · intro good r
    rw [← install_trim part i a r]
    exact Criterion.fits_trim fun c ↦ good (r,c)
  rintro good ⟨r,c⟩
  exact (good r).tests i c

def Reaches (δ : ℝ≥0∞) : Prop :=
  ∀ r, h ≤ (C r δ).greedy.keep i

noncomputable def adviceAt (δ : ℝ≥0∞) : Bits W :=
  Advice.encode h i fun r ↦ (C r δ).greedy

theorem reaches_loss (δ : ℝ≥0∞) (done : Reaches part hh K e f k A i S δ) :
    loss (adviceAt part hh K e f k A i S δ) ≤ δ := by
  apply (worst_iff part hh K e f k A i S _ _).mpr
  intro r
  unfold adviceAt
  rw [install_eq part i _ r (done r)]
  exact (C r δ).greedy_fits.trim i

theorem reaches_iff (δ : ℝ≥0∞) :
    Reaches part hh K e f k A i S δ ↔ critical part hh K e f k A i S ≤ δ := by
  constructor
  · intro done
    exact (iInf_le (loss) _).trans (reaches_loss part hh K e f k A i S δ done)
  intro low r
  obtain ⟨a,best⟩ := attained part hh K e f k A i S
  have fits := (worst_iff part hh K e f k A i S a δ).mp (best.trans_le low)
  exact ((C r δ).reaches_iff i).mpr ⟨_,install_deep part h i a r,fits r⟩

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem critical_le :
    critical part hh K e f k A i S ≤ ENNReal.ofReal ((Y).risk (Y).best) :=
  (iInf_le (loss) (Y).best).trans (worst_le part hh K e f k A i S _)

theorem best_le_critical :
    ENNReal.ofReal ((Y).risk (Y).best) ≤
      ↑(L * ((m+1)+(i.val+1))) * critical part hh K e f k A i S := by
  obtain ⟨a,best⟩ := attained part hh K e f k A i S
  rw [← best]
  exact (ENNReal.ofReal_le_ofReal ((Y).best_le a)).trans (risk_le part hh K e f k A i S a)

theorem reaches_zero :
    Reaches part hh K e f k A i S 0 ↔ ∃ a, (Y).risk a = 0 := by
  rw [reaches_iff]
  constructor
  · intro low
    have le := best_le_critical part hh K e f k A i S
    rw [le_antisymm low bot_le,mul_zero,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at le
    exact ⟨_,le_antisymm le ((Y).risk_nonneg _)⟩
  rintro ⟨a,eq⟩
  have low := (critical_le part hh K e f k A i S).trans
    (ENNReal.ofReal_le_ofReal ((Y).best_le a))
  rwa [eq,ENNReal.ofReal_zero] at low

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
