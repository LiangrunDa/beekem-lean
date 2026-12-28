module

public import Proofs.BeeKEMVariants.D1.Probe.Dense

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable [Fintype A] [Fintype V]

theorem dense_limits {S Q C : ℕ} (m : Layout d k S Q A V)
    (good : Bits d → Finset (Row d k))
    (fast : ∀ y, ∀ f ∈ good y, (m.writes y).card ≤ s ∧ (m.reads y f).card ≤ q)
    (many : 2^d * d^k ≤ (∑ y, (good y).card)*C)
    (hd : 0 < d) [NeZero L] (hl : 2*s ≤ L) :
    ∃ r ≤ d, d^k ≤ 4*L^q*C*r^k ∧
      2^r ≤ 4*L^q*C*(Fintype.card A*Fintype.card V+1)^q := by
  classical
  have : Nonempty (Row d k) := ⟨fun _ ↦ ⟨0,hd⟩⟩
  have large (y : Bits d) (f : Row d k) (hf : f ∈ good y) :
      Fintype.card (A → Fin L) ≤ 2*L^q*(palette m L y f).card :=
    many_samples (fast y f hf).2 ((Nat.mul_le_mul_left 2 (fast y f hf).1).trans hl)
  obtain ⟨h,G,major,hit⟩ := dense_inputs (local_mass (C:=C) large
    (by simpa only [Bits, Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using many))
  obtain ⟨g,size,inG,equal⟩ := fiber G (fun y ↦ stamp q (visible m h y) (m.after y))
  have big := major.trans (Nat.mul_le_mul_left _ size)
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_option,
    Fintype.card_prod,← Nat.mul_assoc, Nat.reduceMul] at big
  have pos : 0 < g.card := by
    apply Nat.pos_of_ne_zero
    intro no
    rw [no,mul_zero] at big
    exact Nat.not_le_of_gt (Nat.pow_pos (by decide)) big
  obtain ⟨y,hy⟩ := card_pos.mp pos

  have few (z : Bits d) (hz : z ∈ g) : (visible m h z).card ≤ q := by
    have hn := hit z (inG hz)
    obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun no ↦ by
      rw [no,mul_zero] at hn
      exact Nat.not_le_of_gt Fintype.card_pos hn))
    obtain ⟨fr,col⟩ := supported (mem_filter.mp hf).2
    apply le_trans _ (fast z f fr).2
    exact card_le_card fun a ha ↦ (sampled col).2 a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have same (f : Row d k) (hf : f ∈ accepted (restrict good (palette m L)) h y) (z : Bits d)
      (hz : z ∈ g) : ∀ j, y (f j) = z (f j) := by
    apply m.agree
    exact fun a ha ↦ compare_stamps m (few y hy) (few z hz) (equal y hy z hz) a
      ((sampled (supported (mem_filter.mp hf).2).2).1 a ha)
  obtain ⟨r,le,row,col⟩ := fixed_bound same
  refine ⟨r,le,?_,?_⟩
  · have lower := (hit y (inG hy)).trans (Nat.mul_le_mul_left _ row)
    simpa only [Row,Fintype.card_fun,Fintype.card_fin,← Nat.mul_assoc,Nat.reduceMul] using lower
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_comm _ g.card]
  exact col.trans big

end BeeKEMVariants.Dynamic.Probe
