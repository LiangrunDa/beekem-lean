module

public import Proofs.BeeKEM.Security.CommonIntervalMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

variable {m q : Nat} {g : DAG} {qs : List (Query (User m))}
  {lo hi : Slot q} {x : User m} {u : Option (User m)}

def Earlier (qs : List (Query (User m))) (lo : Slot q) (s : View) (b : User m) : Prop :=
  ∃ i : Slot q, i < lo ∧ i.val+1 ∈ s ∧ Query.update b (i.val+1) ∈ qs

def Renew (qs : List (Query (User m))) (u : Option (User m)) (lo : Slot q)
    (s : View) (b : User m) : Prop :=
  ∃ e ∈ s, lo.val+1 ≤ e ∧ Query.update b e ∈ qs ∧
    (some b = u → ∀ d ∈ s, ∀ a, Query.add a b d ∈ qs → d < e)

def Refresh (g : DAG) (qs : List (Query (User m))) (u : Option (User m))
    (lo hi : Slot q) : Prop :=
  ∀ j : Slot q, lo ≤ j → j ≤ hi → ∀ a, Query.update a (j.val+1) ∈ qs →
    ∀ b, b ≠ a → Roster.source g qs (j.val+1) b ≠ none →
      (some b = u ∨ Earlier qs lo (g.past (j.val+1)) b) →
      (some b ≠ u ∧ Roster.source g qs (j.val+1) b = some none) ∨
        Renew qs u lo (g.past (j.val+1)) b

theorem Refresh.rostered (ok : Refresh g qs u lo hi) (le : lo ≤ hi) :
    (Select.Interval.mask u lo hi).Rostered g qs := by
  intro j selected
  obtain ⟨left, right⟩ := (Select.Interval.row_iff le).mp selected
  constructor
  · rintro b ⟨⟨a, sent, ne, _, old⟩, active⟩
    refine decide_eq_true fun eq ↦ ?_
    obtain ⟨e, prev, lt, up, after⟩ :=
      (ok j left right a sent b ne (by simp [active]) (.inl eq)).resolve_left
        (fun h ↦ h.1 eq)
    exact old ⟨e, prev, (Nat.succ_pos _).trans_le lt, up, after eq⟩
  · intro i dep
    refine (Select.Interval.row_iff le).mpr ⟨le_of_not_gt fun lt ↦ ?_, dep.lt.le.trans right⟩
    obtain ⟨a, b, sent, ne, past, up, last, active⟩ := dep
    obtain ⟨e, prev, bound, issued, _⟩ :=
      (ok j left right a sent b ne (by simp [active]) (.inr ⟨i, lt, past, up⟩)).resolve_left
        (by simp [active])
    exact (Nat.succ_lt_succ (show i.val < lo.val from lt)).not_ge
      (bound.trans (last.2 e (Finset.mem_insert_of_mem prev) issued))

theorem Refresh.of_group {group : User m → Prop}
    (early : ∀ i : Slot q, i < lo → ∀ b, Query.update b (i.val+1) ∈ qs → group b)
    (skipped : ∀ b, some b = u → group b)
    (received : ∀ j : Slot q, lo ≤ j → j ≤ hi → ∀ a, Query.update a (j.val+1) ∈ qs →
      ∀ b, group b → b ≠ a → Roster.source g qs (j.val+1) b ≠ none →
        Renew qs u lo (g.past (j.val+1)) b) :
    Refresh g qs u lo hi := by
  intro j left right a sent b ne active relevant
  apply Or.inr
  apply received j left right a sent b _ ne active
  rcases relevant with eq | ⟨i, old, _, up⟩
  · exact skipped b eq
  · exact early i old b up

theorem Refresh.of_recovery (r : Select.Interval.Recovery g qs lo hi x) :
    Refresh g qs (some x) lo hi := by
  apply of_group (group := fun b ↦ b = x) r.earlier (fun _ eq ↦ Option.some.inj eq)
  rintro j left right a sent b rfl ne _
  exact ⟨_, r.sent j left right a sent ne, le_rfl, r.rotated, fun _ ↦
    r.joins j left right a sent ne⟩

theorem Refresh.full (g : DAG) (qs : List (Query (User m))) (hi : Slot q) :
    Refresh g qs none 0 hi := by
  rintro _ _ _ _ _ _ _ _ (eq | ⟨i, old, _⟩)
  · contradiction
  · exact ((Fin.zero_le i).not_gt old).elim

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
