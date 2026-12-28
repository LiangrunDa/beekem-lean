module

public import Proofs.BeeKEM.Security.SelectLevelsReserveAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset

abbrev Options (m q : Nat) := User m → Finset (Fin (q+2))

def outside (p : Options m q) (d : Plan m q) := univ.filter (fun x ↦ d x ∉ p x)

def table (p : Options m q) (r : Nat) :=
  univ.filter (fun d : Plan m q ↦ (outside p d).card ≤ r)

variable {p : Options m q} {a : Plan m q} {r : Nat}

theorem outside_iff (x : User m) : x ∈ outside p a ↔ a x ∉ p x := by
  simp [outside]

theorem listed : a ∈ table p r ↔ (outside p a).card ≤ r := by simp [table]

theorem exact_table (p : Options m q) : table p 0 = Fintype.piFinset p := by
  ext a
  simp only [listed,Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem,outside_iff,
    not_not,Fintype.mem_piFinset]

def replacements (a : Plan m q) : Finset (Plan m q) :=
  univ.image (fun y : User m × Fin (q+2) ↦ Function.update a y.1 y.2)

theorem replacements_size (a : Plan m q) :
    (replacements a).card ≤ (m+1)*(q+2) := by
  unfold replacements
  refine card_image_le.trans ?_
  simp [User]

theorem step_table (many : ∀ x, (p x).Nonempty) (r : Nat) :
    table p (r+1) ⊆ (table p r).biUnion replacements := by
  intro a mem
  have cover (b : Plan m q) (ok : b ∈ table p r) (x : User m)
      (same : Function.update b x (a x) = a) : a ∈ (table p r).biUnion replacements :=
    mem_biUnion.mpr ⟨b,ok,mem_image.mpr ⟨(x,a x),mem_univ _,same⟩⟩
  by_cases fit : a ∈ table p r
  · exact cover a fit 0 (Function.update_eq_self _ _)
  have size := listed.mp mem
  have gt := lt_of_not_ge (mt listed.mpr fit)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt gt)
  obtain ⟨e,he⟩ := many x
  let b := Function.update a x e
  have sub : outside p b ⊆ (outside p a).erase x := by
    intro y hy
    rw [outside_iff] at hy
    by_cases eq : y = x
    · subst y
      exact (hy (by simpa only [b,Function.update_self] using he)).elim
    exact mem_erase.mpr ⟨eq,(outside_iff _).mpr (by simpa only [b,Function.update_of_ne eq] using hy)⟩
  refine cover b (listed.mpr ((card_le_card sub).trans ?_)) x ?_
  · rw [card_erase_of_mem hx]
    omega
  simp [b]

theorem table_bound (many : ∀ x, (p x).Nonempty) (r : Nat) :
    (table p r).card ≤ (∏ x, (p x).card) * ((m+1)*(q+2))^r := by
  induction r with
  | zero => simp only [exact_table,Fintype.card_piFinset,pow_zero,mul_one,le_refl]
  | succ r ih =>
    refine (card_le_card (step_table many r)).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _a ∈ table p r, (m+1)*(q+2) := sum_le_sum fun a _ ↦ replacements_size a
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,pow_succ,← mul_assoc (∏ x, (p x).card)]
        exact Nat.mul_le_mul_right _ ih

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
