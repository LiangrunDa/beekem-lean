module

public import Proofs.BeeKEM.Security.CommonIntervalShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open Finset
open Lottery.Retry (Dense failed hits)

variable {m q w L a r : Nat}

def missed (s : Finset (Fin w → Bool)) (a L : Nat) : Finset (Fin (w^L)) :=
  (s.filter fun p ↦ w ≤ a * (hits p).card).biUnion fun p ↦ failed p L

theorem missed_iff {s : Finset (Fin w → Bool)} {n : Fin (w^L)} :
    n ∈ missed s a L ↔ ∃ p ∈ s, Dense a p ∧ n ∈ failed p L := by
  simp only [missed, mem_biUnion, mem_filter, Lottery.Retry.Dense, and_assoc]

theorem bound (s : Finset (Fin w → Bool)) (pos : 0 < a) (r : Nat) :
    2^r * (missed s a (a*r)).card ≤ s.card * w^(a*r) := by
  let tests := s.filter fun p ↦ w ≤ a * (hits p).card
  calc
    _ ≤ 2^r * ∑ p ∈ tests, (failed p (a*r)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _p ∈ tests, w^(a*r) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp ↦ Lottery.Retry.count pos (mem_filter.mp hp).2 r
    _ = tests.card * w^(a*r) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem seed_exists (s : Finset (Fin w → Bool)) (pos : 0 < a)
    (nonempty : 0 < w) (few : s.card < 2^r) :
    ∃ n : Fin (w^(a*r)), ∀ p ∈ s, Dense a p → n ∉ failed p (a*r) := by
  have lt : (missed s a (a*r)).card < w^(a*r) := by
    apply Nat.lt_of_mul_lt_mul_left
    exact (bound s pos r).trans_lt (Nat.mul_lt_mul_of_pos_right few (Nat.pow_pos nonempty))
  have existsOutside : ∃ n : Fin (w^(a*r)), n ∉ missed s a (a*r) := by
    by_contra! all
    rw [eq_univ_of_forall all, card_univ, Fintype.card_fin] at lt
    exact lt_irrefl _ lt
  obtain ⟨n, ok⟩ := existsOutside
  exact ⟨n, fun p mem dense fail ↦ ok (missed_iff.mpr ⟨_, mem, dense, fail⟩)⟩

def length (m q a : Nat) : Nat := a * (size m q + 1)

theorem long (m q : Nat) (pos : 0 < a) : 0 < length m q a := Nat.mul_pos pos (Nat.succ_pos _)

structure Pick (C : Menu m q w) (a : Nat) where
  pos : 0 < a
  seed : Fin (w ^ length m q a)
  hit : ∀ k use t, ¬ Sample.scarce C k use t a →
    (C.draw (long m q pos) seed).chosen k use t = true

theorem exists_pick (C : Menu m q w) (pos : 0 < a) : Nonempty (Pick C a) := by
  obtain ⟨s, small, mem⟩ := checks_finite C
  have few : s.card < 2^(size m q + 1) :=
    small.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  obtain ⟨seed, ok⟩ := seed_exists s pos ((Nat.zero_le C.fallback.val).trans_lt C.fallback.isLt) few
  refine ⟨pos, seed, fun k use t dense ↦ ?_⟩
  exact Bool.eq_true_of_not_eq_false fun fail ↦
    ok _ (mem k use t) (not_not.mp dense) ((Sample.failed_iff C k use _ t seed).mp fail)

variable {C : Menu m q w} (P : Pick C a)

def Pick.menu : Menu m q (length m q a) := C.draw (long m q P.pos) P.seed

theorem Pick.chosen {k : Nat} {use : Access m} {t : Transcript (User m)}
    (dense : ¬ Sample.scarce C k use t a) : P.menu.chosen k use t = true :=
  P.hit _ _ _ dense

theorem Pick.from_original (i : Fin (length m q a)) : ∃ j, P.menu.mask i = C.mask j :=
  ⟨finFunctionFinEquiv.symm P.seed i, rfl⟩

theorem Pick.sound {k : Nat} {use : Access m} {t : Transcript (User m)}
    (found : P.menu.chosen k use t = true) : C.chosen k use t = true := by
  obtain ⟨i, good⟩ := (P.menu.chosen_iff ..).mp found
  obtain ⟨j, eq⟩ := P.from_original i
  exact (C.chosen_iff ..).mpr ⟨j, eq ▸ good⟩

theorem chosen_iff (C : Menu m q w) (k : Nat) (use : Access m) (t : Transcript (User m)) :
    C.chosen k use t = true ↔ ¬ Sample.scarce C k use t w := by
  rw [C.chosen_iff, Sample.scarce, not_not]
  have pos := (Nat.zero_le C.fallback.val).trans_lt C.fallback.isLt
  have iff : 0 < (hits (Sample.check C k use t)).card ↔
      ∃ j, ValidMask use k t (C.mask j) := by
    rw [card_pos]
    exact ⟨fun ⟨j, hit⟩ ↦ ⟨j, (fits_iff ..).mp (mem_filter.mp hit).2⟩,
      fun ⟨j, ok⟩ ↦ ⟨j, mem_filter.mpr ⟨mem_univ _, (fits_iff ..).mpr ok⟩⟩⟩
  rw [← iff, Lottery.Retry.Dense]
  exact ⟨fun h ↦ Nat.le_mul_of_pos_right _ h, fun h ↦ Nat.pos_of_mul_pos_left (pos.trans_le h)⟩

theorem Pick.transfer {k : Nat} {use : Access m} {t : Transcript (User m)}
    (rare : Sample.scarce P.menu k use t (length m q a)) :
    Sample.scarce C k use t a :=
  of_not_not fun dense ↦ (chosen_iff ..).mp (P.chosen dense) rare

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
