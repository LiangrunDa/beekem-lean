module

public import Proofs.BeeKEM.Security.Family
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

def PoolSecure {B : Nat → Type*} (H : ∀ z, B z → Bool → ℝ) (bs : ∀ z, Finset (B z)) :
    Prop :=
  ∃ ε, Negligible ε ∧ ∀ z, ∀ b ∈ bs z, ENNReal.ofReal (Hybrid.gap (H z) b) ≤ ε z

theorem PoolSecure.fixed {B : Type*} {H : Nat → B → Bool → ℝ} {bs : Finset B}
    (secure : ∀ b ∈ bs, Negligible (fun z ↦ ENNReal.ofReal (Hybrid.gap (H z) b))) :
    PoolSecure H (fun _ ↦ bs) := by
  let p := fun b z ↦ ENNReal.ofReal (Hybrid.gap (H z) b)
  refine ⟨_, Negligible.sum_finset (p := p) bs secure, fun z b hb ↦ ?_⟩
  exact Finset.single_le_sum (f := fun i ↦ p i z) (fun _ _ ↦ bot_le) hb

namespace Family

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
  {F : Family U Ω S R} {A : Players U R} {c n q : Nat → Nat}

theorem of_bound {h e : Nat → Nat → ℝ}
    (meas : F.Observable A) (challenges : PolyBound c) (adds : PolyBound n)
    (bound : ∀ z k, 1 ≤ k →
      (F.game z).ki (F.law z) (A z) k ≤
        2 * (c z : ℝ) * (Nat.clog 2 (n z + 2) : ℝ) * (h z k + e z k))
    (smallH : UniformSmall (fun z k ↦ ENNReal.ofReal (h z k)))
    (smallE : UniformSmall (fun z k ↦ ENNReal.ofReal (e z k))) :
    F.Indistinguishable A := by
  refine ⟨meas, ((smallH.add smallE).mul_poly (challenges.ki_factor adds)).mono ?_⟩
  intro z k hk
  let f := 2 * c z * Nat.clog 2 (n z + 2)
  have b : (F.game z).ki (F.law z) (A z) k ≤ (f : ℝ) * (h z k + e z k) := by
    simpa only [f, Nat.cast_mul, Nat.cast_ofNat] using bound z k hk
  apply (ENNReal.ofReal_le_ofReal b).trans
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

variable [DecidableEq U] {P : Nat → Suite} {B C : Nat → Type*}
  {H : ∀ z, B z → Bool → ℝ} {E : ∀ z, C z → Bool → ℝ}
  {bs : ∀ z, Finset (B z)} {cs : ∀ z, Finset (C z)}

theorem of_paths (meas : F.Observable A)
    (challenges : PolyBound c) (adds : PolyBound n)
    (budget : ∀ z, (F.game z).Budget (A z) (c z) (n z))
    (sim : ∀ z, (F.game z).PathSimulations (P z) (F.law z) (A z) (c z)
      (H z) (E z) (bs z) (cs z))
    (hb : ∀ z, (bs z).Nonempty) (hc : ∀ z, (cs z).Nonempty)
    (nike : PoolSecure H bs) (se : PoolSecure E cs) : F.Indistinguishable A := by
  obtain ⟨ε, hε, upperH⟩ := nike
  obtain ⟨δ, hδ, upperE⟩ := se
  have bestH (z : Nat) := Finset.exists_max_image (bs z) (Hybrid.gap (H z)) (hb z)
  have bestE (z : Nat) := Finset.exists_max_image (cs z) (Hybrid.gap (E z)) (hc z)
  choose b ib bestB using bestH
  choose a ia bestA using bestE
  apply of_bound (h := fun z _ ↦ Hybrid.gap (H z) (b z))
    (e := fun z _ ↦ Hybrid.gap (E z) (a z)) meas challenges adds
  · intro z k hk
    exact (Game.paths (budget z) ((sim z).count (budget z)) hk).bound (bestB z) (bestA z)
  · exact ⟨ε, hε, fun z _ _ ↦ upperH z _ (ib z)⟩
  · exact ⟨δ, hδ, fun z _ _ ↦ upperE z _ (ia z)⟩

theorem of_queries (meas : F.Observable A) (poly : PolyBound q)
    (limit : ∀ z, Game.QueryBound (A z) (q z))
    (sim : ∀ z, (F.game z).PathSimulations (P z) (F.law z) (A z) (q z)
      (H z) (E z) (bs z) (cs z))
    (hb : ∀ z, (bs z).Nonempty) (hc : ∀ z, (cs z).Nonempty)
    (nike : PoolSecure H bs) (se : PoolSecure E cs) : F.Indistinguishable A :=
  of_paths meas poly poly (fun z ↦ (limit z).budget _) sim hb hc nike se

end Family
end Proofs.BeeKEM.Security
