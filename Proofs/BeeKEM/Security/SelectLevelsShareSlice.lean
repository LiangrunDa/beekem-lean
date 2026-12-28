module

public import Proofs.BeeKEM.Security.SelectLevelsShareAvoid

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

open Finset

def slice (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (c : Single m q) :
    PublicEvent m := fun z k t ↦ p z k t ∧ owner W d z k t = c z k

theorem maximum (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :
    ∃ c : Single m q, ∀ z k i,
      (W z k).value (fun t ↦ p z k t ∧ owner W d z k t = i) ≤
        (W z k).value (slice W d p c z k) := by
  choose c ok using fun z k ↦ (W z k).best (p z k) (fun i t ↦ owner W d z k t = i)
  exact ⟨c,ok⟩

theorem high_bound (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :
    ∃ c : Single m q, ∀ b z k,
      mass q W (fun z k t ↦ p z k t ∧ high W d b z k t) z k ≤
        (2*z^b : Nat) * mass q W (slice W d p c) z k := by
  classical
  obtain ⟨c,ok⟩ := maximum W d p
  refine ⟨c,fun b z k ↦ ?_⟩
  let j := clipped q z k
  let f := fun (i : Tables m q z) t ↦ p z j t ∧ owner W d z j t = i
  let N := length W d b z j
  let S := (range N).image (entry W d z j)
  have size : S.card ≤ 2*z^b := card_image_le.trans
    ((card_range _).le.trans (length_le _ _ _ _ _))
  calc
    _ ≤ (W z j).value (fun t ↦ ∃ i ∈ S, f i t) := by
      refine (W z j).mono fun t h ↦ ?_
      obtain ⟨l,lt,eq⟩ := large_entry.mp ((common_iff h.2.1).mp h.2.2)
      exact ⟨_,mem_image.mpr ⟨l,mem_range.mpr lt,eq⟩,h.1,rfl⟩
    _ ≤ ∑ i ∈ S, (W z j).value (f i) := (W z j).exists_le f S
    _ ≤ ∑ _ ∈ S, (W z j).value (slice W d p c z j) :=
      sum_le_sum fun i _ ↦ ok z j i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast size : (S.card : ℝ≥0∞) ≤ ↑(2*z^b : Nat)) _

theorem diffuse_iff_slice (sub : ∀ z k t, p z k t → Attention.eligible d z k t) :
    Diffuse W d p ↔ ∀ c, UniformSmall (mass q W (slice W d p c)) := by
  constructor
  · intro diffuse c
    refine (diffuse.2 c).mono (mass_mono fun z k _ _ t h ↦ ⟨h.1,?_⟩)
    rw [← h.2]
    exact owner_valid (sub z k t h.1)
  intro few
  rw [avoids_iff sub]
  obtain ⟨c,ok⟩ := high_bound W d p
  exact fun b ↦ ((few c).mul_poly (Attention.sweep W d b).poly).mono fun z k _ ↦ ok b z k

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
