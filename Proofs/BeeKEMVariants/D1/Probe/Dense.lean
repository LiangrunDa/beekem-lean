module

public import Proofs.BeeKEMVariants.D1.Probe.Class

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable {Y F H : Type} [Fintype Y] [Fintype F] [Fintype H] [DecidableEq F]

def restrict (G : Y → Finset F) (good : Y → F → Finset H) (y : Y) (f : F) :=
  if f ∈ G y then good y f else ∅

omit [Fintype Y] [Fintype F] [Fintype H] in
theorem supported {G : Y → Finset F} {good : Y → F → Finset H}
    {y : Y} {f : F} {h : H} (ok : h ∈ restrict G good y f) :
    f ∈ G y ∧ h ∈ good y f := by
  by_cases hf : f ∈ G y <;> simp_all [restrict]

theorem local_mass {a C : ℕ} {G : Y → Finset F} {good : Y → F → Finset H}
    (budget : ∀ y, ∀ f ∈ G y, Fintype.card H ≤ a * (good y f).card)
    (many : Fintype.card Y * Fintype.card F ≤ (∑ y, (G y).card)*C) :
    Fintype.card Y * Fintype.card F * Fintype.card H ≤
      a*C * ∑ y, ∑ f, (restrict G good y f).card := by
  have bound (y : Y) : (G y).card * Fintype.card H ≤
      a * ∑ f, (restrict G good y f).card := by
    rw [mul_sum]
    have sat (f : F) :
        (if f ∈ G y then Fintype.card H else 0) ≤ a * (restrict G good y f).card := by
      by_cases hf : f ∈ G y
      · simpa only [hf,restrict,ite_true] using budget y f hf
      simp [hf]
    have h := sum_le_sum (s:=univ) fun f _ ↦ sat f
    rw [← sum_filter] at h
    simpa using h
  calc
    _ ≤ ((∑ y, (G y).card)*C) * Fintype.card H := Nat.mul_le_mul_right _ many
    _ = C * ∑ y, (G y).card * Fintype.card H := by
      rw [← sum_mul,mul_comm _ C,mul_assoc]
    _ ≤ C * ∑ y, a * ∑ f, (restrict G good y f).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun y _ ↦ bound y)
    _ = _ := by rw [← mul_sum,← mul_assoc,mul_comm C]

end BeeKEMVariants.Dynamic.Probe
