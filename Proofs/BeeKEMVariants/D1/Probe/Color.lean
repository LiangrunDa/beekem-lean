module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Proofs.BeeKEMVariants.D1.Probe.Cylinders

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

variable [Fintype A] [DecidableEq A] [NeZero L]

def samples (L : ℕ) [NeZero L] (R W : Finset A) : Finset (A → Fin L) :=
  pins R (fun _ ↦ 0) \ (W \ R).biUnion fun a ↦ pins (insert a R) (fun _ ↦ 0)

theorem sampled {R W : Finset A} {h : A → Fin L} (hh : h ∈ samples L R W) :
    (∀ a ∈ R, h a = 0) ∧ (∀ a ∈ W, h a = 0 → a ∈ R) := by
  obtain ⟨hr, hw⟩ := mem_sdiff.mp hh
  refine ⟨pinned.mp hr, ?_⟩
  intro a ha hz
  by_contra hn
  apply hw
  refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,hn⟩,pinned.mpr ?_⟩
  intro b hb
  rcases mem_insert.mp hb with rfl | hb
  · exact hz
  exact pinned.mp hr b hb

theorem widen (R : Finset A) {a : A} (ha : a ∉ R) (v : A → Fin L) :
    (pins (insert a R) v).card * L = (pins R v).card := by
  have t := pin_count (insert a R) v
  have u := pin_count R v
  rw [Fintype.card_fin,card_insert_of_notMem ha,pow_succ',← mul_assoc] at t
  rw [Fintype.card_fin] at u
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L))) (t.trans u.symm)

theorem many_samples {R W : Finset A} (hr : R.card ≤ q) (hw : 2 * W.card ≤ L) :
    Fintype.card (A → Fin L) ≤ 2 * L^q * (samples L R W).card := by
  let v : A → Fin L := fun _ ↦ 0
  let P := pins R v
  let J (a : A) := pins (insert a R) v
  let B := (W \ R).biUnion J
  have hB : B.card * L ≤ W.card * P.card := calc
    _ ≤ (∑ a ∈ W \ R, (J a).card) * L :=
      Nat.mul_le_mul_right L card_biUnion_le
    _ = (W \ R).card * P.card := by
      rw [sum_mul]
      have aux (a : A) (ha : a ∈ W \ R) : (J a).card * L = P.card :=
        widen R (mem_sdiff.mp ha).2 v
      rw [sum_congr rfl aux, sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right P.card (card_le_card sdiff_subset)
  have small : 2 * B.card ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (NeZero.ne L))
    rw [mul_assoc, Nat.mul_comm P.card]
    exact (Nat.mul_le_mul_left 2 hB).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hw)
  have half : P.card ≤ 2 * (samples L R W).card := by
    have cover : P.card ≤ (samples L R W).card + B.card := card_le_card_sdiff_add_card
    omega
  have eq := pin_count R v
  rw [Fintype.card_fin] at eq
  rw [Fintype.card_fun,Fintype.card_fin,← eq]
  exact (Nat.mul_le_mul half (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hr)).trans
    (by rw [mul_assoc, mul_assoc, Nat.mul_comm (samples L R W).card])

end BeeKEMVariants.Dynamic.Probe
