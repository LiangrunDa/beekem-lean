module

public import Proofs.BeeKEM.Security.SelectLevelsShareTag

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

noncomputable def length (W : Law m) (d : Target.Selectors m q) (b z k : Nat) :=
  (W z k).cutoff (serves d z k) (Attention.eligible d z k) (z^b)

noncomputable def entry (W : Law m) (d : Target.Selectors m q) (z k : Nat) :=
  (W z k).pick (serves d z k) (Attention.eligible d z k)

theorem length_le (W : Law m) (d : Target.Selectors m q) (b z k : Nat) :
    length W d b z k ≤ 2*z^b := (W z k).cutoff_le ..

theorem large_entry : large W d b z k i ↔
    ∃ j < length W d b z k, entry W d z k j = i :=
  large_iff.trans ((W z k).popular_iff _ _ _ (valid d z k))

theorem high_iff : high W d b z k t ↔
    Attention.eligible d z k t ∧ ∃ i, large W d b z k i ∧ serves d z k i t := by
  apply and_congr_right
  intro yes
  simp only [common_iff yes,large_iff]
  exact (W z k).hot_iff _ _ _ (valid d z k) yes

theorem low_eq (W : Law m) (d : Target.Selectors m q) (b z k : Nat) :
    low W d b z k =
      (W z k).rare (serves d z k) (Attention.eligible d z k) (backup d z k) (z^b) := by
  funext t
  apply propext
  apply and_congr_right
  intro yes
  rw [common_iff yes,large_iff]
  rfl

theorem low_hit (W : Law m) (d : Target.Selectors m q) (b z k : Nat) (i : Tables m q z) :
    (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ low W d b z k t ∧ serves d z k i t) ≤ 1 := by
  rw [← Nat.cast_pow,low_eq]
  exact (W z k).rare_single _ _ _ (valid d z k) _ _

theorem low_cover (W : Law m) (d : Target.Selectors m q) (C : References m q) (b z k : Nat) :
    (z : ℝ≥0∞)^b * (W z k).value
      (fun t ↦ low W d b z k t ∧ Spot.inBook d C z k t) ≤ C.width z := by
  rw [← Nat.cast_pow,low_eq]
  exact (W z k).rare_directory _ _ _ (valid d z k) _ (C.table z k)

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
