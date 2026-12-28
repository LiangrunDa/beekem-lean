module

public import Proofs.BeeKEMVariants.D1.Probe.Fraction

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable [Fintype A] [Fintype V]

theorem limits (m : Layout d k s q A V) (hd : 0 < d) [NeZero L] (hl : 2*s ≤ L) :
    ∃ r ≤ d, d^k ≤ 4*L^q*r^k ∧
      2^r ≤ 4*L^q*(Fintype.card A*Fintype.card V+1)^q := by
  have co (y : Bits d) (f : Row d k) (_ : f ∈ (univ : Finset (Row d k))) :
      (m.writes y).card ≤ s ∧ (m.reads y f).card ≤ q := ⟨m.small y,m.short y f⟩
  simpa only [mul_one] using dense_limits m (fun _ ↦ univ) co (C:=1)
    (by simp [Bits,Row]) hd hl

end BeeKEMVariants.Dynamic.Probe
