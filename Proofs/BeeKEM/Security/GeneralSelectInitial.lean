module

public import Proofs.BeeKEM.Security.GeneralSelectScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

variable {U : Type} [DecidableEq U] {x : U} {s : View} {j c k r : Nat} {qs : List (Query U)}

def added (qs : List (Query U)) (s : View) (x : U) : View :=
  s.filter fun i ↦ (joins qs).any fun p ↦ decide (p.2 = (x,i))

theorem mem_added : j ∈ added qs s x ↔ j ∈ s ∧ ∃ a, Query.add a x j ∈ qs := by
  simp only [added, Finset.mem_filter, List.any_eq_true, Prod.exists, mem_joins,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨mem, a, b, i, h, rfl, rfl⟩
    exact ⟨mem, a, h⟩
  · rintro ⟨mem, a, h⟩
    exact ⟨mem, a, x, j, h, rfl, rfl⟩

def lastAdd (qs : List (Query U)) (s : View) (x : U) : Nat :=
  (added qs s x).sup id

theorem lastAdd_lt (pos : 0 < j) :
    lastAdd qs s x < j ↔ ∀ i ∈ s, ∀ a, Query.add a x i ∈ qs → i < j := by
  rw [lastAdd, Finset.sup_lt_iff pos]
  simp only [mem_added, id_eq]
  constructor
  · exact fun all i hi a add ↦ all i ⟨hi, a, add⟩
  · rintro all i ⟨hi, a, add⟩
    exact all i hi a add

def afterAdds (qs : List (Query U)) (s : View) (x : U) (r : Nat) : Bool :=
  (updates qs).all fun u ↦
    decide (u.1 = x → u.2 ∈ s → r < u.2 → lastAdd qs s x < u.2)

theorem afterAdds_iff : afterAdds qs s x r = true ↔
    ∀ a i j, i ∈ s → j ∈ s → Query.add a x i ∈ qs → Query.update x j ∈ qs → r < j → i < j := by
  simp only [afterAdds, List.all_eq_true, Prod.forall, mem_updates, decide_eq_true_eq]
  constructor
  · intro all a i j hi hj add rot late
    exact (lastAdd_lt ((Nat.zero_le _).trans_lt late)).mp (all x j rot rfl hj late) i hi a add
  · rintro all b j rot rfl hj late
    exact (lastAdd_lt ((Nat.zero_le _).trans_lt late)).mpr fun i hi a add ↦
      all a i j hi hj add rot late

def initAt (qs : List (Query U)) (s : View) (x : U) (k c : Nat) : Bool :=
  (decide (c ∈ s) && afterAdds qs s x c) || decide (k ≤ later qs s x (lastAdd qs s x))

theorem initAt_iff : initAt qs s x k c = true ↔
    ∃ r, (∀ a i j, i ∈ s → j ∈ s → Query.add a x i ∈ qs → Query.update x j ∈ qs →
      r < j → i < j) ∧
    ((r ≤ c ∧ c ∈ s) ∨ k ≤ ((Security.rotations qs s x).filter (r < ·)).card) := by
  rw [initAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, afterAdds_iff,
    decide_eq_true_eq, later_eq]
  constructor
  · rintro (⟨seen, before⟩ | many)
    · exact ⟨c, before, .inl ⟨le_rfl, seen⟩⟩
    · refine ⟨lastAdd qs s x, ?_, .inr many⟩
      intro a i j hi _ add _ late
      exact (lastAdd_lt ((Nat.zero_le _).trans_lt late)).mp late i hi a add
  · rintro ⟨r, before, ⟨le, seen⟩ | many⟩
    · exact .inl ⟨seen, fun a i j hi hj add rot late ↦
        before a i j hi hj add rot (le.trans_lt late)⟩
    · right
      refine many.trans (Finset.card_le_card ?_)
      intro j hj
      obtain ⟨mem, late⟩ := Finset.mem_filter.mp hj
      obtain ⟨seen, rot⟩ := mem_rotations.mp mem
      refine Finset.mem_filter.mpr ⟨mem, (lastAdd_lt ((Nat.zero_le _).trans_lt late)).mpr ?_⟩
      exact fun i hi a add ↦ before a i j hi seen add rot late

def initial (qs : List (Query U)) (k c : Nat) (x : U) : Bool :=
  (leaks qs).all fun z ↦ decide (z.1 = x → initAt qs z.2 x k c = true)

theorem initial_iff : initial qs k c x = true ↔ Archive.InitialGone qs k c x := by
  simp only [initial, List.all_eq_true, Prod.forall, mem_leaks, decide_eq_true_eq, initAt_iff]
  constructor
  · exact fun all s leak ↦ all x s leak rfl
  · rintro ok b s leak rfl
    exact ok s leak

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
