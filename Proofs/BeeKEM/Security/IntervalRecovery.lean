module

public import Proofs.BeeKEM.Security.IntervalMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable {g : DAG} {qs : List (Query (User m))} {lo i : Slot q} {x : User m} {s : View}
    {t : Transcript (User m)} {k : Nat}

def Delivered (qs : List (Query (User m))) (c : Nat) (x : User m) (s : View) : Prop :=
  c ∈ s ∧ ∀ a j l, j ∈ s → l ∈ s → Query.add a x j ∈ qs →
    Query.update x l ∈ qs → c < l → j < l

def Before (qs : List (Query (User m))) (start : Nat) (x : User m) (s : View) : Prop :=
  ∀ r ∈ s, Query.update x r ∈ qs → r < start

structure Recovery (g : DAG) (qs : List (Query (User m))) (lo i : Slot q) (x : User m) : Prop where
  ordered : lo ≤ i
  rotated : Query.update x (lo.val+1) ∈ qs
  earlier : ∀ u : Slot q, u < lo → ∀ b, Query.update b (u.val+1) ∈ qs → b = x
  sent : ∀ j : Slot q, lo ≤ j → j ≤ i → ∀ a, Query.update a (j.val+1) ∈ qs → x ≠ a →
    lo.val+1 ∈ g.past (j.val+1)
  joins : ∀ j : Slot q, lo ≤ j → j ≤ i → ∀ a, Query.update a (j.val+1) ∈ qs → x ≠ a →
    ∀ p ∈ g.past (j.val+1), ∀ b, Query.add b x p ∈ qs → p < lo.val+1
  snapshots : ∀ b s, Query.compromise b s ∈ qs →
    Delivered qs (i.val+1) b s ∨ (b = x ∧ Before qs (lo.val+1) b s)

theorem Recovery.rows (r : Recovery g qs lo i x) : Replaced g qs lo i := by
  intro j lj jr a sent b ne u lt _ rot
  obtain rfl := r.earlier u lt b rot
  exact ⟨_, r.sent j lj jr a sent ne, le_rfl, r.rotated⟩

theorem Recovery.leaf (r : Recovery g qs lo i x) : Retired g qs lo i x := by
  intro j lj jr a up ne _
  exact ⟨_, r.sent j lj jr a up ne, Nat.succ_pos _, r.rotated, r.joins j lj jr a up ne⟩

theorem Recovery.initial (r : Recovery g qs lo i x) (b : User m) (ne : b ≠ x) :
    Archive.InitialGone qs k (i.val+1) b := by
  intro v leak
  have got := (r.snapshots b v leak).resolve_right fun h ↦ ne h.1
  exact ⟨_, got.2, .inl ⟨le_rfl, got.1⟩⟩

theorem Recovery.later (r : Recovery g qs lo i x) :
    Archive.OutsideOrLast g qs k lo.val (i.val+1) := by
  intro b v leak missing u present up late _
  have before := ((r.snapshots b v leak).resolve_left fun h ↦ missing h.1).2 u present up
  exact (before.not_ge late).elim

theorem Recovery.covers (r : Recovery t.dag t.log lo i x) (k : Nat) :
    (menu m q).CoversRequired k i t := by
  apply Interval.covers (u := some x) r.ordered r.rows _ _ r.later
  · rintro b eq
    exact (Option.some.inj eq).symm ▸ r.leaf
  · exact fun b ne ↦ r.initial b (fun h ↦ ne (congrArg some h))

def Late (qs : List (Query (User m))) (c : Nat) : Prop :=
  ∀ b s, Query.compromise b s ∈ qs → Delivered qs c b s

theorem Late.covers (later : Late t.log (i.val+1)) (k : Nat) :
    (menu m q).CoversRequired k i t := by
  refine Interval.covers (u := none) (lo := 0) (Fin.zero_le _) ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ a lt
    exact ((Fin.zero_le a).not_gt lt).elim
  · simp
  · intro b _ v leak
    have got := later b v leak
    exact ⟨_, got.2, .inl ⟨le_rfl, got.1⟩⟩
  · intro b v leak missing
    exact (missing (later b v leak).1).elim

def Good (i : Slot q) (t : Transcript (User m)) : Prop :=
  Late t.log (i.val+1) ∨ ∃ lo x, Recovery t.dag t.log lo i x

theorem Good.covers (cert : Good i t) (k : Nat) : (menu m q).CoversRequired k i t := by
  rcases cert with h | ⟨lo,x,h⟩
  · exact h.covers k
  · exact h.covers k

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval
