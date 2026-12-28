module

public import Proofs.BeeKEM.Security.CommonIntervalLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping

open CoveringArray (Agrees)
open Finset

variable {m q k d a L : Nat} {t : Transcript (User m)} {use : Access m}
    {s : Finset (Slot q)} {initial : User m → Bool} {v : Slot q → Bool}
    {key : Labels q} {F : Fin L → Grouping m q} {j : Fin L} {pos : 0 < L}

theorem pins_subset (stable : (grouped initial key).Stable k use t s v) :
    pins key initial k use t ⊆ s := by
  intro i pin
  by_contra notin
  have ok := stable_iff.mp stable _
    (compatible s v (fun _ ↦ !(pattern key use t i)))
  have eq := agree_of_valid ok i pin
  simp [extend, notin] at eq

theorem Separate.works (group : Separate key initial k use t)
    (entry : F j = grouped initial key) :
    (template F pos).Works k use t d j ↔ (pins key initial k use t).card ≤ d := by
  rw [works_iff, entry]
  exact ⟨fun ⟨_, _, count, stable⟩ ↦ (card_le_card (pins_subset stable)).trans count,
    fun count ↦ ⟨_, _, count, separate_iff.mp group⟩⟩

def count (key : Labels q) (initial : User m → Bool) (k : Nat) (use : Access m)
    (t : Transcript (User m)) :=
  2^(q+1 - (pins key initial k use t).card)

theorem accepted_le (entry : F j = grouped initial key) :
    ((template F pos).accepted k use t j).card ≤ count key initial k use t := by
  let A := (template F pos).accepted k use t j
  have free : Binary.changing A ⊆ (pins key initial k use t)ᶜ := by
    intro b active
    refine mem_compl.mpr fun pin ↦ ?_
    apply Binary.fixed _ active (b := pattern key use t b)
    intro y mem
    have ok := Template.accepted_iff.mp mem
    change ValidMask use k t ((F j).mask y) at ok
    rw [entry] at ok
    exact agree_of_valid ok b pin
  have le := card_le_card free
  rw [card_compl, Fintype.card_fin] at le
  exact (Binary.card_le A).trans (Nat.pow_le_pow_right (by decide) le)

theorem Separate.accepted (group : Separate key initial k use t)
    (entry : F j = grouped initial key) :
    ((template F pos).accepted k use t j).card = count key initial k use t := by
  apply le_antisymm (accepted_le entry)
  have sub : CoveringArray.good (pins key initial k use t) (pattern key use t) ⊆
      (template F pos).accepted k use t j := by
    intro y mem
    rw [Template.accepted_iff]
    change ValidMask use k t ((F j).mask y)
    rw [entry, group.valid_iff]
    exact (mem_filter.mp mem).2
  simpa only [Slot, Fintype.card_fin, count] using
    (CoveringArray.good_lower ..).trans (card_le_card sub)

def plan (initial : Fin L → User m → Bool) (key : Fin L → Labels q)
    (pos : 0 < L) : Template m q L (q+1) :=
  template (fun j ↦ grouped (initial j) (key j)) pos

theorem total {initial : Fin L → User m → Bool} {key : Fin L → Labels q}
    (groups : ∀ j, Separate (key j) (initial j) k use t) :
    (Lottery.Retry.hits (Sample.check (plan initial key pos).menu k use t)).card =
      ∑ j, count (key j) (initial j) k use t := by
  rw [← Template.accepted_sum]
  exact sum_congr rfl fun j _ ↦ (groups j).accepted rfl

theorem dense_iff {initial : Fin L → User m → Bool} {key : Fin L → Labels q}
    (groups : ∀ j, Separate (key j) (initial j) k use t) :
    ¬ Sample.scarce (plan initial key pos).menu k use t a ↔
      L * 2^(q+1) ≤ a * ∑ j, count (key j) (initial j) k use t := by
  rw [Sample.scarce, not_not, Lottery.Retry.Dense, total groups]

def single (initial : User m → Bool) (key : Labels q) :=
  plan (fun _ ↦ initial) (fun _ ↦ key) (by decide : 0 < 1)

theorem Separate.dense (group : Separate key initial k use t) :
    ¬ Sample.scarce (single initial key).menu k use t a ↔ 2^(pins key initial k use t).card ≤ a := by
  unfold single
  rw [dense_iff (fun _ ↦ group)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
  have le : (pins key initial k use t).card ≤ q+1 := by
    simpa only [Slot, Fintype.card_fin] using card_le_univ (pins key initial k use t)
  have eq : 2^(q+1) = 2^(pins key initial k use t).card * count key initial k use t := by
    rw [count, ← pow_add, Nat.add_sub_of_le le]
  rw [eq]
  exact Nat.mul_le_mul_right_iff (show 0 < count key initial k use t by unfold count; positivity)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping
