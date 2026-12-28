module

public import Proofs.BeeKEM.Security.GeneralSelectConcurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

variable {U : Type} {a x : U} {s : View} {i j c k : Nat} {qs : List (Query U)}

def updates (qs : List (Query U)) : List (U × Nat) :=
  qs.filterMap fun
    | .update u i => some (u,i)
    | _ => none

def joins (qs : List (Query U)) : List (U × U × Nat) :=
  qs.filterMap fun
    | .add a x i => some (a,x,i)
    | _ => none

def leaks (qs : List (Query U)) : List (U × View) :=
  qs.filterMap fun
    | .compromise u s => some (u,s)
    | _ => none

@[simp] theorem mem_updates : (x,i) ∈ updates qs ↔ Query.update x i ∈ qs := by
  rw [updates, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, eq⟩
    cases q <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact hq
  · exact fun h ↦ ⟨_, h, rfl⟩

@[simp] theorem mem_joins : (a,x,i) ∈ joins qs ↔ Query.add a x i ∈ qs := by
  rw [joins, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, eq⟩
    cases q <;> try contradiction
    obtain ⟨rfl, both⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    exact hq
  · exact fun h ↦ ⟨_, h, rfl⟩

@[simp] theorem mem_leaks : (x,s) ∈ leaks qs ↔ Query.compromise x s ∈ qs := by
  rw [leaks, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, eq⟩
    cases q <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact hq
  · exact fun h ↦ ⟨_, h, rfl⟩

variable [DecidableEq U]

def later (qs : List (Query U)) (s : View) (x : U) (i : Nat) : Nat :=
  (s.filter fun j ↦ i < j ∧ (x,j) ∈ updates qs).card

theorem later_eq (qs : List (Query U)) (s : View) (x : U) (i : Nat) :
    later qs s x i = ((Security.rotations qs s x).filter (i < ·)).card := by
  unfold later
  congr 1
  ext j
  simp only [Finset.mem_filter, mem_updates, mem_rotations]
  tauto

def latest (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) (i : Nat) : Bool :=
  decide (i ∈ g.atEvent c) && (updates qs).all fun p ↦
    decide (p.1 = x → p.2 ∈ g.atEvent c → p.2 ≤ i)

theorem latest_iff (g : DAG) :
    latest g qs c x i = true ↔ Archive.LastRotation g qs c x i := by
  simp only [latest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    mem_updates, Archive.LastRotation]
  constructor
  · exact fun h ↦ ⟨h.1, fun j hj rot ↦ h.2 x j rot rfl hj⟩
  · rintro ⟨mem, last⟩
    exact ⟨mem, fun _ j rot eq hj ↦ last j hj (eq ▸ rot)⟩

omit [DecidableEq U] in
def advanced (g : DAG) (qs : List (Query U)) (k c : Nat) (s : View) : Bool :=
  decide (k = 0) || (updates qs).any fun p ↦ decide (p.2 ∈ s ∧ p.2 ∉ g.past c)

omit [DecidableEq U] in
theorem advanced_iff (g : DAG) :
    advanced g qs k c s = true ↔ Archive.Advanced g qs k c s := by
  simp only [advanced, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Prod.exists,
    mem_updates, Archive.Advanced]
  constructor
  · rintro (rfl | ⟨u, j, rot, mem, apart⟩) pos
    · contradiction
    · exact ⟨j, mem, ⟨u, rot⟩, apart⟩
  · intro hit
    by_cases pos : 0 < k
    · obtain ⟨j, mem, ⟨u, rot⟩, apart⟩ := hit pos
      exact .inr ⟨u, j, rot, mem, apart⟩
    · exact .inl (Nat.eq_zero_of_not_pos pos)

def refreshed (qs : List (Query U)) (s : View) (x : U) : Bool :=
  (updates qs).any fun p ↦ decide (p.1 = x ∧ p.2 ∈ s ∧ 0 < p.2) &&
    (joins qs).all fun r ↦ decide (r.2.1 = x → r.2.2 ∈ s → r.2.2 < p.2)

theorem refreshed_iff :
    refreshed qs s x = true ↔ ∃ i ∈ s, 0 < i ∧ Query.update x i ∈ qs ∧
      ∀ j ∈ s, ∀ u, Query.add u x j ∈ qs → j < i := by
  simp only [refreshed, List.any_eq_true, Prod.exists, mem_updates, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Prod.forall, mem_joins]
  constructor
  · rintro ⟨u, i, rot, ⟨rfl, mem, pos⟩, ok⟩
    exact ⟨i, mem, pos, rot, fun j hj a add ↦ ok a u j add rfl hj⟩
  · rintro ⟨i, mem, pos, rot, ok⟩
    refine ⟨x, i, rot, ⟨rfl, mem, pos⟩, ?_⟩
    rintro a b j add rfl hj
    exact ok j hj a add

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
