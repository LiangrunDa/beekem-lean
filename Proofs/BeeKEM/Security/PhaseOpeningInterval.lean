module

public import Proofs.BeeKEM.Security.PhaseOpeningDAG
public import Proofs.BeeKEM.Security.IntervalRecovery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

variable {P : Suite} {d : Nat} {v : BeeKEM.Sample (User m) P}

structure Boundary (qs : List (Query (User m))) (x : User m) (e c : Nat) : Prop where
  pos : 0 < e
  up : Query.update x e ∈ qs
  first : ∀ j, 0 < j → j < e → ∀ a b, Query.add a b j ∉ qs
  stayed : ∀ a j, 0 < j → Query.add a x j ∉ qs
  leaks : ∀ b s, Query.compromise b s ∈ qs →
    Interval.Delivered qs c b s ∨ (b = x ∧ ∀ r ∈ s, r < e)

theorem Boundary.only (cut : Boundary qs x e c) (aligned : Roster.Aligned v g qs)
    (pos : 0 < d) (le : d ≤ e) (up : Query.update a d ∈ qs) : a = x := by
  obtain ⟨old, τ, eq⟩ := update_of_log aligned cut.pos cut.up
  obtain ⟨new, σ, ne⟩ := update_of_log aligned pos up
  have left := sole aligned new fun j hj ↦ cut.first _ (aligned.positive _ (v.closed d new hj))
    ((v.net.dag.ranked hj).trans_le le)
  have right := sole aligned old fun j hj ↦ cut.first _ (aligned.positive _ (v.closed e old hj))
    (v.net.dag.ranked hj)
  rw [eq] at right
  rw [ne] at left
  exact left.trans right.symm

theorem Boundary.good (cut : Boundary t.log x e (i.val+1))
    (aligned : Roster.Aligned v t.dag t.log) (order : Ordered v)
    (entries : Timing.EntryLog t.dag t.log) (target : IsUpdate t.log (i.val+1)) :
    Interval.Good i t := by
  rcases le_total e (i.val+1) with le | le
  · let lo : Wide.Slot q := ⟨e-1, by omega⟩
    have eq : lo.val+1 = e := Nat.sub_add_cancel cut.pos
    refine .inr ⟨lo,x,?_,eq.symm ▸ cut.up,?_,?_,?_,?_⟩
    · exact Fin.le_def.mpr (by omega)
    · intro u lt b up
      exact cut.only aligned (Nat.succ_pos _) (by rw [← eq]; exact Nat.succ_le_succ lt.le) up
    · intro j lj _ a up diff
      rw [eq]
      exact sent aligned order cut.pos cut.up cut.first up
        (by rw [← eq]; exact Nat.succ_le_succ lj) diff
    · intro j _ _ a _ _ p _ b add
      by_contra! large
      exact cut.stayed b p (Nat.succ_pos _ |>.trans_le large) add
    · intro b s leak
      exact (cut.leaks b s leak).imp_right fun h ↦
        ⟨h.1, fun r hr _ ↦ eq.symm ▸ h.2 r hr⟩
  obtain ⟨a, up⟩ := target
  obtain rfl := cut.only aligned (Nat.succ_pos _) le up
  refine .inr ⟨i,a,le_rfl,up,?_,?_,?_,?_⟩
  · intro u lt b rot
    exact cut.only aligned (Nat.succ_pos _) ((Nat.succ_le_succ lt.le).trans le) rot
  · intro j _ ji b rot ne
    exact (ne (cut.only aligned (Nat.succ_pos _) ((Nat.succ_le_succ ji).trans le) rot).symm).elim
  · intro j _ _ b _ _ p _ y add
    by_contra! large
    exact cut.stayed y p (Nat.succ_pos _ |>.trans_le large) add
  intro b s leak
  rcases cut.leaks b s leak with late | ⟨rfl,_⟩
  · exact .inl late
  by_cases mem : i.val+1 ∈ s
  · exact .inl ⟨mem, fun a j _ hj _ add _ _ ↦
      (cut.stayed a j (entries.positive _ _ leak j hj) add).elim⟩
  exact .inr ⟨rfl, entries.later leak (Nat.succ_pos _) up mem⟩

end Opening
end Proofs.BeeKEM.Security.Live.Phase
