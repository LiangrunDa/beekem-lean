module

public import Proofs.BeeKEM.Security.CommonIntervalFlip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary

open CoveringArray (Agrees)
open Pins.Count (Bound)

section Count

variable {n m w r y z : Nat}

theorem lift (le : n+r ≤ m) (fraction : 2^r * z ≤ 3^r * y)
    (bound : Bound y n w) : Bound z m w := by
  apply Pins.Count.size _ le
  unfold Bound
  calc
    _ = (2^r * z) * (2^n * 3^w) := by rw [pow_add]; ring
    _ ≤ (3^r * y) * (2^n * 3^w) := Nat.mul_le_mul_right _ fraction
    _ = 3^r * (y * 2^n * 3^w) := by ring
    _ ≤ 3^r * (3^n * 4^w) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [pow_add]; ring

end Count

variable {α : Type} [Fintype α] {F H : Finset (Assignment α)}

theorem card_le (F : Finset (Assignment α)) : F.card ≤ 2^(changing F).card := by
  classical
  let f : F → ((changing F) → Bool) := fun x i ↦ x.val i.val
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ changing F
    · exact congrFun eq ⟨i, hi⟩
    exact compatible y.property i hi x.val x.property
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective f inj

theorem Improves.lift {w : Nat} (gain : Improves F H)
    (bound : Bound H.card (changing H).card w) : Bound F.card (changing F).card w :=
  gain.elim (fun ok ↦ Binary.lift ok.1 ok.2 bound) (fun ok ↦ Binary.lift ok.1 ok.2 bound)

variable [DecidableEq α]

theorem PairwiseTest.extract (test : PairwiseTest F) (live : F.Nonempty) :
    ∃ s : Finset α, ∃ v, (∀ x, Agrees s v x → x ∈ F) ∧
      Bound F.card (changing F).card sᶜ.card := by
  induction F using WellFounded.induction (measure fun G : Finset (Assignment α) ↦
    (changing G).card).wf with
  | h F ih =>
    by_cases full : ∀ v, Compatible F v → v ∈ F
    · obtain ⟨v, hv⟩ := live
      refine ⟨(changing F)ᶜ, v, fun x yes ↦ full x ?_, ?_⟩
      · exact fun i off y hy ↦ (compatible hv i off y hy).trans
          (yes i (Finset.mem_compl.mpr off)).symm
      rw [compl_compl]
      exact Binary.lift (r := 0) (n := (changing F).card) (y := 2^(changing F).card)
        le_rfl (by simpa only [pow_zero, one_mul] using card_le F) (Pins.Count.full le_rfl)
    push Not at full
    obtain ⟨v, ok, bad⟩ := full
    obtain ⟨i, hi, b, gain⟩ := test.improve live ok bad
    obtain ⟨s, pattern, valid, count⟩ := ih _ (part_drop hi b) (test.part i b) (part_live hi b)
    exact ⟨s, pattern, fun x agree ↦ part_sub (valid x agree), gain.lift count⟩

theorem PairwiseTest.ratio (test : PairwiseTest F) (live : F.Nonempty) :
    ∃ s : Finset α, ∃ v, (∀ x, Agrees s v x → x ∈ F) ∧
      4^s.card * F.card ≤ 3^s.card * 2^Fintype.card α := by
  obtain ⟨s, v, valid, bound⟩ := test.extract live
  have top := Pins.Count.size bound (Finset.card_le_univ _)
  have le := Pins.Count.ratio top (Finset.card_le_univ _)
  rw [← Finset.card_compl, compl_compl] at le
  exact ⟨s, v, valid, le⟩

theorem PairwiseTest.cube {a : Nat} (test : PairwiseTest F)
    (dense : 2^Fintype.card α ≤ a * F.card) :
    ∃ s : Finset α, ∃ v, (∀ x, Agrees s v x → x ∈ F) ∧ 2^s.card ≤ a^3 := by
  have pos : 0 < F.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) dense)
  obtain ⟨s, v, valid, le⟩ := test.ratio (Finset.card_pos.mp pos)
  refine ⟨s, v, valid, Pins.Count.cube (Nat.le_of_mul_le_mul_right ?_ pos)⟩
  rw [Nat.mul_assoc]
  exact le.trans (Nat.mul_le_mul_left _ dense)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary
