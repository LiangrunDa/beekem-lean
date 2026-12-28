module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Compress
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {D : Type} [Fintype D] (h : D → ℕ → Bool) (t : ℕ → Bool)

def live (i : ℕ) : Finset D := univ.filter fun v ↦ ∀ j < i, h v j = t j

def column (i : ℕ) (side : Bool) : Finset D :=
  (live h t i).filter fun v ↦ h v i = side

theorem live_mem (v : D) (i : ℕ) : v ∈ live h t i ↔ ∀ j < i, h v j = t j := by
  simp [live]

theorem live_initial : live h t 0 = univ := by
  ext v
  simp [live]

theorem live_next (i : ℕ) : live h t (i+1) = column h t i (t i) := by
  ext v
  simp only [column,mem_filter,live_mem]
  constructor
  · intro w
    exact ⟨fun j hj ↦ w j (by omega),w i (by omega)⟩
  · rintro ⟨a,b⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · exact a j l
    · exact b

theorem first_sensitive (v : D) (i : ℕ) :
    v ∈ column h t i (! t i) ↔ (∀ j < i, h v j = t j) ∧ h v i ≠ t i := by
  simp only [column,mem_filter,live_mem]
  cases h v i <;> cases t i <;> simp

theorem once (v : D) {i j : ℕ} (hi : v ∈ column h t i (! t i))
    (hj : v ∈ column h t j (! t j)) : i = j := by
  rw [first_sensitive] at hi hj
  exact le_antisymm (le_of_not_gt fun l ↦ hj.2 (hi.1 j l))
    (le_of_not_gt fun l ↦ hi.2 (hj.1 i l))

theorem column_split (i : ℕ) (s : Bool) :
    (column h t i s).card + (column h t i (!s)).card = (live h t i).card := by
  have u : column h t i (!s) = (live h t i).filter (fun v ↦ ¬ h v i = s) := by
    ext v
    simp only [column,mem_filter]
    cases h v i <;> cases s <;> simp
  rw [u]
  exact card_filter_add_card_filter_not _

theorem initial_charge (n : ℕ) :
    ∑ i ∈ range n, (column h t i (! t i)).card + (live h t n).card = Fintype.card D := by
  induction n with
  | zero => simp [live_initial]
  | succ n ih =>
    have z := column_split h t n (t n)
    rw [sum_range_succ,live_next]
    omega

theorem bit_follow (v : D) (hv : ∀ i, h v i = t i) (n : ℕ) :
    0 < (live h t n).card :=
  card_pos.mpr ⟨v,(live_mem h t v _).2 fun j _ ↦ hv j⟩

theorem activation_bound (v : D) (hv : ∀ i, h v i = t i) (n : ℕ) :
    ∑ i ∈ range n, (column h t i (! t i)).card ≤ Fintype.card D - 1 := by
  have p := bit_follow h t v hv n
  have q := initial_charge h t n
  omega

def price (i : ℕ) :=
  -log (((column h t i (t i)).card:ℝ)/(live h t i).card)

theorem record_loss (v : D) (hv : ∀ i, h v i = t i) (n : ℕ) :
    ∑ i ∈ range n, price h t i =
      log (Fintype.card D) - log (live h t n).card := by
  induction n with
  | zero => simp [live_initial]
  | succ n ih =>
    rw [sum_range_succ,ih,price,← live_next,log_div]
    · ring
    · exact (Nat.cast_pos.mpr (bit_follow h t v hv (n+1))).ne'
    · exact (Nat.cast_pos.mpr (bit_follow h t v hv n)).ne'

theorem total_loss (v : D) (hv : ∀ i, h v i = t i) (n : ℕ) :
    ∑ i ∈ range n, price h t i ≤ log (Fintype.card D) := by
  rw [record_loss h t v hv]
  exact sub_le_self _ (log_nonneg (by exact_mod_cast bit_follow h t v hv n))

theorem score_swap (h' : D → ℕ → Bool) (e : Equiv.Perm D)
    (he : ∀ v j, h v j = h' (e v) j) (i : ℕ) (s : Bool) :
    (column h t i s).card = (column h' t i s).card := by
  have r : (column h t i s).map e.toEmbedding = column h' t i s := by
    ext u
    rw [mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa only [column,mem_filter,live_mem,he,Equiv.coe_toEmbedding] using hv
    · intro hu
      refine ⟨e.symm u,?_,e.apply_symm_apply u⟩
      simpa only [column,mem_filter,live_mem,he,Equiv.apply_symm_apply] using hu
  rw [← r,card_map]

theorem prefix_only (t' : ℕ → Bool) {i : ℕ} (h' : ∀ j < i, t j = t' j) (s : Bool) :
    column h t i s = column h t' i s := by
  ext v
  simp only [column,mem_filter,live_mem]
  exact and_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [h' j hj]) Iff.rfl

end
end BeeKEM.GateFlow
