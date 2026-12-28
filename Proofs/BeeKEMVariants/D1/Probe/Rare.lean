module

public import Proofs.BeeKEMVariants.D1.Probe.Fraction
public import Proofs.BeeKEMVariants.D1.Transport.ProbeLimit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

open Proofs.BeeKEM.Variants.C1.ProbeLimit

variable {B c u w S Q : ℕ}

theorem tags_fit {a v : ℕ} (big : scale q u w c ≤ B)
    (size : a * v ≤ 2 ^ w * rows B q ^ c) : a * v + 1 ≤ 2 ^ (B ^ 2) := by
  let w' := w+(B-scale q u w c)
  have eq : B = scale q u w' c := by unfold w'; unfold scale at *; omega
  exact poly_labels eq (size.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))

theorem rare [Fintype A] [Fintype V] (big : scale (q+1) u w c ≤ B)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B (q+1) ^ c)
    (m : Layout (B^4) (6*(q+1)+3) S Q A V)
    (good : Bits (B^4) → Finset (Row (B^4) (6*(q+1)+3)))
    (fast : ∀ y, ∀ f ∈ good y, (m.writes y).card ≤ B^4*u ∧ (m.reads y f).card ≤ q) :
    (∑ y, (good y).card)*B^6 < 2^(B^4)*(B^4)^(6*(q+1)+3) := by

  have large : 10 * (q+1+1) ≤ B := by unfold scale at big;omega
  have pos : 0 < B := by omega
  have : NeZero (B^6) := ⟨(Nat.pow_pos pos).ne'⟩
  have room : 2*u+1 ≤ B^2 := by
    have cap : 2*u+1 ≤ B := by unfold scale at big;omega
    exact cap.trans (by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide))
  have hue := colors (Nat.mul_comm (B^4) u).le room
  apply Nat.lt_of_not_ge
  intro plenty
  obtain ⟨r,_,row,col⟩ := dense_limits (L:=B^6) m good fast plenty (Nat.pow_pos pos)
    (Nat.le_of_succ_le hue)
  apply impossible_at (L:=B^6) (r:=r) large le_rfl (tags_fit big size)
  · rwa [pow_succ (B^6),← mul_assoc 4]
  rw [pow_succ (B^6),← mul_assoc 4]
  exact col.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_succ _)))

end BeeKEMVariants.Dynamic.Probe
