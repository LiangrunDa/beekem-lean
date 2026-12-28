module

public import Proofs.BeeKEMVariants.D1.Probe.Model

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

section Cylinders

variable [Fintype A] [DecidableEq A] [Fintype V]

def pins (R : Finset A) (v : A → V) : Finset (A → V) :=
  Fintype.piFinset fun a ↦ if a ∈ R then {v a} else univ

theorem pinned {R : Finset A} {v h : A → V} :
    h ∈ pins R v ↔ ∀ a ∈ R, h a = v a := by
  rw [pins,Fintype.mem_piFinset]
  constructor
  · intro hit a ha
    simpa [ha] using hit a
  · intro ok a
    by_cases ha : a ∈ R
    · simp [ha,ok a ha]
    simp [ha]

theorem pin_count (R : Finset A) (v : A → V) :
    (pins R v).card * Fintype.card V ^ R.card = Fintype.card V ^ Fintype.card A := by
  have factor : (∏ a : A, if a ∈ R then Fintype.card V else 1) =
      Fintype.card V ^ R.card := by
    rw [← prod_filter]
    simp
  rw [pins,Fintype.card_piFinset,← factor,← prod_mul_distrib]
  have eq (a : A) :
      (if a ∈ R then {v a} else (univ : Finset V)).card *
        (if a ∈ R then Fintype.card V else 1) = Fintype.card V := by
    by_cases h : a ∈ R <;> simp [h]
  simp_rw [eq]
  simp

end Cylinders

end BeeKEMVariants.Dynamic.Probe
