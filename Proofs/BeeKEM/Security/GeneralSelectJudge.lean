module

public import Proofs.BeeKEM.Security.GeneralSelectInitial
public import Proofs.BeeKEM.Security.GeneralSelectPick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

variable {m q : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {i c k : Nat} {s : View}

def timing (g : DAG) (qs : List (Query (User m))) (k c i : Nat) (x : User m) (s : View) : Bool :=
  decide (c ∈ s ∧ c ∉ g.past i) ||
    ((decide (i ∈ g.atEvent c) && advanced g qs k c s) ||
      (latest g qs c x i || decide (k ≤ later qs s x i)))

theorem timing_iff : timing g qs k c i x s = true ↔
    (c ∈ s ∧ c ∉ g.past i) ∨ (i ∈ g.atEvent c ∧ Archive.Advanced g qs k c s) ∨
      Archive.LastRotation g qs c x i ∨ k ≤ ((Security.rotations qs s x).filter (i < ·)).card := by
  simp only [timing, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, advanced_iff,
    latest_iff, later_eq]

def timed (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k c : Nat) : Bool :=
  ((List.finRange (m+1)).all fun a ↦ decide (M.initial a = true → initial qs k c a = true)) &&
  ((List.finRange (q+1)).all fun e ↦ decide (M.row e = true →
    (leaks qs).all (fun z ↦ decide (e.val+1 ∈ z.2 → (z.1,e.val+1) ∈ updates qs →
      timing g qs k c (e.val+1) z.1 z.2 = true)) = true))

theorem timed_iff : timed M g qs k c = true ↔ M.Timed g qs k c := by
  simp only [timed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, initial_iff, Prod.forall, mem_leaks, mem_updates, timing_iff, Mask.Timed]

def prepared (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (i : Nat) (x : User m) :
    Bool :=
  ((List.finRange (m+1)).all fun b ↦ decide (b ≠ x →
    M.initial b = true ∨ refreshed qs (g.past i) b = true)) &&
    (updates qs).all fun p ↦ decide (p.2 ∈ g.past i → M.row (Repeated.slot q p.2) = true)

theorem prepared_iff : prepared M g qs i x = true ↔
    (∀ b, b ≠ x → M.initial b = true ∨ ∃ e ∈ g.past i,
      0 < e ∧ Query.update b e ∈ qs ∧ ∀ j ∈ g.past i, ∀ u, Query.add u b j ∈ qs → j < e) ∧
    (∀ e ∈ g.past i, IsUpdate qs e → M.row (Repeated.slot q e) = true) := by
  simp only [prepared, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, refreshed_iff, Prod.forall, mem_updates]
  apply and_congr_right
  intro _
  constructor
  · rintro ok e he ⟨b, rot⟩
    exact ok b e rot he
  · exact fun ok b e rot he ↦ ok e he ⟨b, rot⟩

def past (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (updates qs).all fun p ↦ decide (0 < p.2 → p.2 ≤ q+1 → M.row (Repeated.slot q p.2) = true →
    prepared M g qs p.2 p.1 = true)

theorem past_iff : past M g qs = true ↔ M.Past g qs := by
  simp only [past, List.all_eq_true, Prod.forall, mem_updates, decide_eq_true_eq, prepared_iff]
  exact ⟨fun ok i pos le a up mark ↦ ok a i up pos le mark,
    fun ok a i up pos le mark ↦ ok i pos le a up mark⟩

def rule (k : Nat) : Rule m q :=
  fun i M g qs ↦ past M g qs && timed M g qs k (i.val+1)

theorem rule_iff {e : Slot q} :
    rule k e M g qs = true ↔ M.Past g qs ∧ M.Timed g qs k (e.val+1) := by
  rw [rule, Bool.and_eq_true, past_iff, timed_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
