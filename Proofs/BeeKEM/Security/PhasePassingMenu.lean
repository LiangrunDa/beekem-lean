module

public import Proofs.BeeKEM.Security.IntervalMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Passing

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

def mask (owner : Option (User m)) (cut i : Wide.Slot q) : Mask m q where
  initial x := decide (some x ≠ owner)
  row j := decide (j = i ∨ j < min cut i)

def menu (m q : Nat) : Select.Menu m q (Interval.width m q) where
  mask i r :=
    let p : Fin (m+2) × Wide.Slot q := finProdFinEquiv.symm r
    mask (finSuccEquiv _ p.1) p.2 i
  active _ _ := decide_eq_true (.inl rfl)
  fallback := Interval.index none (0 : Wide.Slot q)

theorem menu_eq (owner : Option (User m)) (cut i : Wide.Slot q) :
    (menu m q).mask i (Interval.index owner cut) = mask owner cut i := by
  simp only [menu,Interval.index,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def row (c : Nat) (i : Wide.Slot q) : Wide.Slot q :=
  ⟨min c i.val,(min_le_right _ _).trans_lt i.isLt⟩

theorem marked {owner : Option (User m)} :
    (mask owner (row c i) i).row j = true ↔ j = i ∨ (j.val+1 ≤ c ∧ j < i) := by
  simp only [mask,row,decide_eq_true_eq,lt_min_iff,Fin.lt_def]
  apply or_congr Iff.rfl
  omega

theorem fixed {owner : Option (User m)} (cut : Wide.Slot q)
    (yes : (mask owner cut i).row j = true) : j ≤ i := by
  have h : j = i ∨ j < min cut i := of_decide_eq_true yes
  exact h.elim Eq.le (fun lt ↦ (lt.trans_le (min_le_right _ _)).le)

structure Staged (x : User m) (c : Nat) (g : DAG) (qs : List (Query (User m))) : Prop where
  only : ∀ y s, Query.compromise y s ∈ qs → y = x
  later : ∀ e, 0 < e → Query.update x e ∈ qs → c < e
  earlier : ∀ a e, 0 < e → Query.update a e ∈ qs → x ≠ a →
    e ≤ c ∧ ¬ Entered qs (g.past e) x

theorem Staged.required (h : Staged x c g qs) (i : Wide.Slot q) :
    (mask (some x) (row c i) i).Required g qs := by
  intro j yes
  constructor
  · rintro b ⟨a,up,ne,entered,_⟩
    refine decide_eq_true fun eq ↦ ?_
    have := Option.some.inj eq
    subst b
    exact (h.earlier _ _ (Nat.succ_pos _) up ne).2 entered
  · rintro l ⟨a,b,up,ne,old,rot,_⟩
    have lt := g.ranked old
    refine marked.mpr (.inr ⟨?_,lt_of_lt_of_le (Nat.lt_of_succ_lt_succ lt) (fixed _ yes)⟩)
    by_cases same : x = b
    · subst b
      exact lt.le.trans (h.earlier a _ (Nat.succ_pos _) up ne).1
    exact (h.earlier b _ (Nat.succ_pos _) rot same).1

theorem Staged.timed (h : Staged x c g qs) (k : Nat) (i : Wide.Slot q) :
    (mask (some x) (row c i) i).Timed g qs k (i.val+1) := by
  apply Mask.Safe.timed
  apply Mask.Safe.of_seen
  · intro b initial
    exact .absent fun s leak ↦ (of_decide_eq_true
      (show decide (some b ≠ some x) = true from initial)) (congrArg some (h.only _ _ leak))
  intro b v leak j yes mem up
  obtain rfl := h.only b v leak
  rcases marked.mp yes with eq | ⟨le,_⟩
  · subst j
    exact ⟨le_rfl,mem⟩
  exact ((h.later _ (Nat.succ_pos _) up).not_ge le).elim

theorem Staged.cover (h : Staged x c t.dag t.log) (k : Nat) (i : Wide.Slot q) :
    (menu m q).CoversRequired k i t := by
  refine ⟨Interval.index (some x) (row c i),?_⟩
  rw [menu_eq]
  exact ⟨h.required i,h.timed k i⟩

theorem unrestricted (no : ∀ x s, Query.compromise x s ∉ t.log) (k : Nat) (i : Wide.Slot q) :
    (menu m q).CoversRequired k i t := by
  refine ⟨Interval.index none i,?_⟩
  rw [menu_eq]
  constructor
  · intro j yes
    refine ⟨fun x _ ↦ decide_eq_true (by simp),?_⟩
    intro l old
    have early := old.lt.trans_le (fixed _ yes)
    exact decide_eq_true (.inr (lt_min early early))
  exact (Mask.Safe.of_absent (fun _ _ _ ↦ no _ _) (fun _ _ h ↦ (no _ _ h).elim)).timed

end Passing
end Proofs.BeeKEM.Security.Live.Phase
