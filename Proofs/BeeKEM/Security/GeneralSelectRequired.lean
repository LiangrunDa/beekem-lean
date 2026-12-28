module

public import Proofs.BeeKEM.Security.GeneralCreator
public import Proofs.BeeKEM.Security.GeneralSelectLatestScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {i j : Slot q} {b : User m}

def Entered (qs : List (Query (User m))) (s : View) (b : User m) : Prop :=
  Query.create b 0 ∈ qs ∨ ∃ e ∈ s, ∃ u, Query.add u b e ∈ qs

def Renewed (qs : List (Query (User m))) (s : View) (b : User m) : Prop :=
  ∃ e ∈ s, 0 < e ∧ Query.update b e ∈ qs ∧
    ∀ j ∈ s, ∀ u, Query.add u b j ∈ qs → j < e

def RequiresInitial (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Prop :=
  ∃ a, Query.update a (i.val+1) ∈ qs ∧ b ≠ a ∧
    Entered qs (g.past (i.val+1)) b ∧ ¬ Renewed qs (g.past (i.val+1)) b

def RequiresRow (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Prop :=
  ∃ a b, Query.update a (i.val+1) ∈ qs ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
    Query.update b (j.val+1) ∈ qs ∧ Archive.LastRotation g qs (i.val+1) b (j.val+1)

def Mask.Required (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ i, M.row i = true →
    (∀ b, RequiresInitial g qs i b → M.initial b = true) ∧
    (∀ j, RequiresRow g qs i j → M.row j = true)

theorem RequiresRow.before (h : RequiresRow g qs i j) :
    j.val+1 ∈ g.past (i.val+1) := by
  obtain ⟨_, _, _, _, earlier, _⟩ := h
  exact earlier

theorem RequiresRow.lt (h : RequiresRow g qs i j) : j < i :=
  Nat.lt_of_succ_lt_succ (g.ranked h.before)

theorem RequiresRow.latest (h : RequiresRow g qs i j) :
    ∃ b, Query.update b (j.val+1) ∈ qs ∧ Archive.LastRotation g qs (i.val+1) b (j.val+1) := by
  obtain ⟨_, b, _, _, _, rest⟩ := h
  exact ⟨b, rest⟩

theorem slot_number (i : Slot q) : Repeated.slot q (i.val+1) = i := by
  apply Fin.ext
  exact Repeated.slot_val i.isLt
theorem Mask.LatestPast.required (past : M.LatestPast g qs) : M.Required g qs := by
  intro i hi
  have act := past (i.val+1) (Nat.succ_pos _) i.isLt
  rw [slot_number] at act
  constructor
  · rintro b ⟨a, up, ne, _, old⟩
    exact (act a up hi b ne).1.resolve_right old
  · rintro j ⟨a, b, up, ne, before, event, last⟩
    have mark := (act a up hi b ne).2 _ before event last
    rwa [slot_number] at mark

end Proofs.BeeKEM.Security.Live.Wide.Select
