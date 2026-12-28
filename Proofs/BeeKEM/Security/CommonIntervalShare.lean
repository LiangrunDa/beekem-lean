module

public import Proofs.BeeKEM.Security.CommonIntervalWiring

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template

open Finset
open Lottery.Retry (bits hits)
open Binary (Assignment)

variable {m q k d a b L w : Nat} {t : Transcript (User m)} {use : Access m}
    {F : Template m q L w}

theorem accepted_card (F : Template m q L w) (k : Nat) (use : Access m)
    (t : Transcript (User m)) (j : Fin L) :
    (F.accepted k use t j).card ≤ 2^w := by
  simpa only [Assignment, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    card_le_univ (F.accepted k use t j)

theorem accepted_fiber (F : Template m q L w) (k : Nat) (use : Access m)
    (t : Transcript (User m)) (j : Fin L) :
    ((hits (Sample.check F.menu k use t)).filter
      (fun r ↦ (finProdFinEquiv.symm r).1 = j)).card = (F.accepted k use t j).card := by
  apply card_bij' (fun r _ ↦ bits w (finProdFinEquiv.symm r).2)
    (fun x _ ↦ finProdFinEquiv (j, (bits w).symm x))
  · intro r hr
    obtain ⟨yes, eq⟩ := mem_filter.mp hr
    subst j
    exact accepted_iff.mpr ((fits_iff ..).mp (mem_filter.mp yes).2)
  · intro x hx
    have ok := (fits_iff ..).mpr (accepted_iff.mp hx)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [Sample.check, menu, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using ok
    · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  · intro r hr
    obtain ⟨_, eq⟩ := mem_filter.mp hr
    subst j
    rw [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  · intro x _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem accepted_sum (F : Template m q L w) (k : Nat) (use : Access m)
    (t : Transcript (User m)) :
    ∑ j, (F.accepted k use t j).card = (hits (Sample.check F.menu k use t)).card := by
  simp_rw [← accepted_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem dense_iff_sum :
    ¬ Sample.scarce F.menu k use t a ↔ L * 2^w ≤ a * ∑ j, (F.accepted k use t j).card := by
  rw [accepted_sum, Sample.scarce, not_not]
  rfl

theorem dense_entry (dense : ¬ Sample.scarce F.menu k use t a) :
    ∃ j, 2^w ≤ a * (F.accepted k use t j).card := by
  by_contra! all
  have lt := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨F.fallback⟩) fun j _ ↦ all j
  rw [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lt
  exact lt.not_ge (dense_iff_sum.mp dense)

theorem Wired.supports (wires : F.Wired) (dense : ¬ Sample.scarce F.menu k use t a) :
    F.Supports k use t (Pins.pinBudget a) := by
  obtain ⟨j, ok⟩ := dense_entry dense
  exact ⟨j, wires.works ok⟩

def rich (F : Template m q L w) (k : Nat) (use : Access m) (t : Transcript (User m))
    (a : Nat) : Finset (Fin L) :=
  univ.filter fun j ↦ 2^w ≤ a * (F.accepted k use t j).card

theorem mem_rich {j : Fin L} :
    j ∈ F.rich k use t a ↔ 2^w ≤ a * (F.accepted k use t j).card := by
  rw [rich, mem_filter, and_iff_right (mem_univ _)]

theorem many_rich (dense : ¬ Sample.scarce F.menu k use t a) :
    L ≤ (2*a) * (F.rich k use t (2*a)).card := by
  let s := F.rich k use t (2*a)
  have one (j : Fin L) : (2*a) * (F.accepted k use t j).card ≤
      2^w + if j ∈ s then 2*a*2^w else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (accepted_card ..)).trans (Nat.le_add_left _ _)
    · rename_i no
      rw [Nat.add_zero]
      exact le_of_not_ge (mt mem_rich.mpr no)
  have le := sum_le_sum (s := univ) fun j _ ↦ one j
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
    Nat.mul_assoc 2 a] at le
  have twice := Nat.mul_le_mul_left 2 (dense_iff_sum.mp dense)
  have mul := twice.trans le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w by positivity)
  change L * 2^w ≤ (2*a*s.card)*2^w
  rw [Nat.mul_comm (2*a), Nat.mul_assoc]
  omega

def Share (F : Template m q L w) (k : Nat) (use : Access m) (t : Transcript (User m))
    (b d : Nat) : Prop :=
  ∃ s : Finset (Fin L), L ≤ b * s.card ∧ ∀ j ∈ s, F.Works k use t d j

theorem Wired.share (wires : F.Wired) (dense : ¬ Sample.scarce F.menu k use t a) :
    F.Share k use t (2*a) (Pins.pinBudget (2*a)) :=
  ⟨_, many_rich dense, fun _ mem ↦ wires.works (mem_rich.mp mem)⟩

theorem Share.dense (share : F.Share k use t b d) :
    ¬ Sample.scarce F.menu k use t (b * 2^d) := by
  obtain ⟨s, le, ok⟩ := share
  exact not_not.mpr (dense_of_many ok ((Nat.mul_le_mul_right (2^d) le).trans_eq
    (Nat.mul_right_comm b s.card _)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Template
