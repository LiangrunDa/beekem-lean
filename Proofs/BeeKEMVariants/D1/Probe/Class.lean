module

public import Proofs.BeeKEMVariants.D1.Probe.Visible

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

theorem fixed_bound {y : Bits d} {G : Finset (Bits d)} {F : Finset (Row d k)}
    (same : ∀ f ∈ F, ∀ z ∈ G, ∀ j, y (f j) = z (f j)) :
    ∃ r ≤ d, F.card ≤ r^k ∧ G.card * 2^r ≤ 2^d := by
  classical
  let T := univ.filter fun i : Fin d ↦ ∀ z ∈ G, y i = z i
  have fs : F ⊆ Fintype.piFinset (fun _ : Fin k ↦ T) := by
    intro f hf
    rw [Fintype.mem_piFinset]
    exact fun j ↦ mem_filter.mpr ⟨mem_univ _, fun z hz ↦ same f hf z hz j⟩
  have gs : G ⊆ pins T y := by
    intro z hz
    exact pinned.mpr fun i hi ↦ ((mem_filter.mp hi).2 z hz).symm
  refine ⟨T.card,by simpa using card_le_univ T,?_,?_⟩
  · simpa [Fintype.card_piFinset] using card_le_card fs
  have eq := pin_count T y
  rw [Fintype.card_bool,Fintype.card_fin] at eq
  exact (Nat.mul_le_mul_right (2^T.card) (card_le_card gs)).trans_eq eq

end BeeKEMVariants.Dynamic.Probe
