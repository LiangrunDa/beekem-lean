module

public import Proofs.BeeKEM.Security.PhaseWindowRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Branch

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}
open Timing
variable {i j : Wide.Slot q} {x : User m} {s : View}

variable {g : DAG} {qs : List (Query (User m))} {cut : Nat}

def rows (cut : Nat) (i j : Wide.Slot q) := decide (j.val+1 ≤ cut ∨ j = i)

def menu (m q cut : Nat) : Common.Menu m q (q+1) where
  mask i := Relay.mask m (rows cut i)
  fallback := 0

theorem row (i j : Wide.Slot q) :
    ((menu m q cut).mask i).row j = true ↔ j.val+1 ≤ cut ∨ j = i :=
  by simp only [menu, Relay.mask, rows, decide_eq_true_eq]

def Arrived (cut : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    ∃ d, Checkpoint qs d ∧ d ∈ s ∧ cut ≤ d ∧ ∀ j ∈ s, ∀ a, Query.add a x j ∈ qs → j ≤ d

def Local (cut : Nat) (g : DAG) (qs : List (Query (User m))) (i : Wide.Slot q) : Prop :=
  ∀ a, Query.update a (i.val+1) ∈ qs →
    ∀ b, b ≠ a → Roster.active g qs (i.val+1) b = true →
      ∀ e ∈ g.past (i.val+1), Query.update b e ∈ qs → e ≤ cut

def Solo (cut : Nat) (qs : List (Query (User m))) (x : User m) : Prop :=
  ∀ e, cut < e → ∀ b, Query.update b e ∈ qs → b = x

theorem Solo.locality (h : Solo cut qs x) (g : DAG) (i : Wide.Slot q) : Local cut g qs i := by
  intro a sent b ne _ e old rot
  by_contra hi
  have late := Nat.lt_of_not_ge hi
  exact ne ((h e late b rot).trans (h _ (late.trans (g.ranked old)) a sent).symm)

theorem Local.of_early (early : i.val+1 ≤ cut) : Local cut g qs i :=
  fun _ _ _ _ _ _ old _ ↦ (g.ranked old).le.trans early

theorem Local.replaced (h : Local cut g qs i) : Relay.Replaced (rows cut i) g qs := by
  intro j mark a sent b ne active l off old rot
  have bound : l.val+1 ≤ cut := by
    rcases of_decide_eq_true mark with early | rfl
    · exact (g.ranked old).le.trans early
    exact h a sent b ne active _ old rot
  exact (Bool.false_ne_true (off.symm.trans (decide_eq_true (Or.inl bound)))).elim

theorem Arrived.reached (h : Arrived cut qs)
    (point : i.val+1 ≤ cut ∨ Checkpoint qs (i.val+1)) :
    Relay.Reached (rows cut i) qs := by
  intro b v leak
  obtain ⟨d,base,seen,cap,order⟩ := h b v leak
  by_cases later : d < i.val+1 ∧ i.val+1 ∈ v
  · refine ⟨_,point.resolve_left (fun le ↦ later.1.not_ge (le.trans cap)),later.2,?_,?_⟩
    · exact fun j old a join ↦ (order j old a join).trans later.1.le
    · intro j mark _ _
      rcases of_decide_eq_true mark with early | rfl
      · exact (early.trans cap).trans later.1.le
      exact le_rfl
  refine ⟨d,base,seen,order,?_⟩
  intro j mark mem _
  rcases of_decide_eq_true mark with early | rfl
  · exact early.trans cap
  exact le_of_not_gt fun lt ↦ later ⟨lt,mem⟩

theorem usable_entry (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (seen : Arrived cut t.log) (locality : Local cut t.dag t.log i)
    (point : i.val+1 ≤ cut ∨ Checkpoint t.log (i.val+1)) :
    usable k t ((menu m q cut).mask i) :=
  Relay.usable_of_suffix real safe locality.replaced ((seen.reached point).suffix real)

theorem checkpoint (hit : Common.Targets use qs i) : Checkpoint qs (i.val+1) := by
  obtain ⟨⟨a,c,_,ask⟩,up⟩ := hit
  exact ⟨⟨a,c,ask⟩,Nat.succ_pos _,up⟩

theorem checked (pos : 0 < cut) (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (seen : Arrived cut t.log)
    (locality : ∀ i : Wide.Slot q, Common.Targets use t.log i → Local cut t.dag t.log i) :
    check (menu m q cut) use k t = true := by
  rw [check, Bool.and_eq_true, available_iff, checkRows_iff]
  have first : (0 : Wide.Slot q).val+1 ≤ cut := pos
  refine ⟨⟨0,usable_entry real safe seen (Local.of_early first) (.inl first)⟩,?_⟩
  intro i hit
  exact ⟨i,(row i i).mpr (.inr rfl),usable_entry real safe seen (locality _ hit)
    (.inr (checkpoint hit))⟩

theorem checked_solo (pos : 0 < cut) (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (seen : Arrived cut t.log) (only : Solo cut t.log x) :
    check (menu m q cut) use k t = true :=
  checked pos real safe seen fun i _ ↦ only.locality _ i

end Branch

end Proofs.BeeKEM.Security.Live.Phase
