module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalLower

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

def limited (c : Seed m q h) (N : Profile m q) (T : Finset (Coord m q)) :=
  T.filter fun a ↦ level N a < want c a

noncomputable def pressure (c : Seed m q h) (N : Profile m q) (T : Finset (Coord m q)) : ℝ :=
  ∑ a ∈ limited c N T, (1 : ℝ) / (level N a + 1)

theorem pressure_nonneg : 0 ≤ pressure c N T :=
  sum_nonneg fun _ _ ↦ by positivity

theorem pressure_le : pressure c N T ≤ (limited c N T).card := by
  unfold pressure
  calc
    _ ≤ ∑ _a ∈ limited c N T, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      exact div_le_one_of_le₀ (by simp) (by positivity)
    _ = _ := by simp

theorem pressure_bound :
    pressure c N T ≤ (Fintype.card (Coord m q) : ℝ) :=
  pressure_le.trans (Nat.cast_le.mpr (card_le_univ _))

theorem pressure_mono {c' : Seed m q h} {T' : Finset (Coord m q)}
    (le : Contains N M) (cap : ∀ a ∈ T, want c a ≤ want c' a) (sub : T ⊆ T') :
    pressure c N T ≤ pressure c' M T' := by
  have inc : limited c N T ⊆ limited c' M T' := by
    intro a mem
    obtain ⟨ha,lt⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨sub ha,(Retention.level_le le a).trans_lt (lt.trans_le (cap a ha))⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (f := fun a ↦ (1 : ℝ)/(level M a + 1))
    (fun _ _ _ ↦ by positivity))
  exact sum_le_sum fun a _ ↦ one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (Retention.level_le le a) 1)

namespace Weight

variable (w)

theorem upper_eq (c : Seed m q h) (N : Profile m q) (T : Finset (Coord m q)) :
    w.upper c N T = pressure c N T / w.step := by
  rw [upper,pressure,limited,sum_filter,sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases high : level N a < want c a
  · rw [penalty,ite_eq_right high.not_ge,ite_eq_left high]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp [penalty,not_lt.mp high,high]

theorem upper_iff {x : ℝ} :
    w.upper c N T ≤ x ↔ pressure c N T ≤ x * w.step := by
  rw [upper_eq,div_le_iff₀ (show (0 : ℝ) < w.step by exact_mod_cast w.step_pos)]

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
