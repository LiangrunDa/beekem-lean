module

public import Proofs.BeeKEM.Security.LiveAdaptiveAdvance

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

inductive Chain : Status U → Public.Group U P → List (Query U) → Public.Group U P → Prop
  | nil (v g) : Chain v g [] g
  | cons {v g d z q qs} (next : Advance g d) (valid : Local v g d q)
      (rest : Chain (v.record q) d qs z) : Chain v g (q :: qs) z

namespace Chain

variable {v : Status U} {g d z : Public.Group U P} {qs : List (Query U)}
    {a x : U} {i j c : Nat} {s : View} (run : Chain v g qs z)

include run

theorem advance : Advance g z := by
  induction run with
  | nil => exact .refl _
  | cons next _ _ ih => exact next.trans ih

theorem noChallenge : Query.challenge x c i ∉ qs := by
  induction run with
  | nil => simp
  | cons _ valid _ ih =>
    intro hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact valid
    · exact ih tail

theorem added (add : Query.add a x j ∈ qs) : j = 0 ∨ g.rank ≤ j := by
  induction run with
  | nil => contradiction
  | cons next valid _ ih =>
    rcases List.mem_cons.mp add with rfl | tail
    · exact valid.imp_right (fun eq ↦ eq.1.ge)
    · exact (ih tail).imp_right (fun le ↦ next.rank.trans le)

theorem rotated (up : Query.update x i ∈ qs) : i = 0 ∨ g.rank ≤ i := by
  induction run with
  | nil => contradiction
  | cons next valid _ ih =>
    rcases List.mem_cons.mp up with rfl | tail
    · exact valid.imp_right (fun eq ↦ eq.1.ge)
    · exact (ih tail).imp_right (fun le ↦ next.rank.trans le)

theorem snapshot (leak : Query.compromise x s ∈ qs) : v.eligible x ∧ g.inbox x ⊆ s := by
  induction run with
  | nil => contradiction
  | cons next valid _ ih =>
    rcases List.mem_cons.mp leak with rfl | tail
    · exact ⟨valid.1, valid.2.ge⟩
    obtain ⟨earlier, got⟩ := ih tail
    exact ⟨Status.eligible_record _ _ earlier, (next.inbox x).trans got⟩

theorem earlier (leak : Query.compromise x s ∈ qs) (add : Query.add a x j ∈ qs)
    (seen : j ∈ s) (prior : v.updated x) : j = 0 := by
  induction run with
  | nil => contradiction
  | @cons v g d z q qs next valid rest ih =>
    rcases List.mem_cons.mp leak with rfl | later
    · have inbox : s = g.inbox x := valid.2
      have old : j < g.rank := lt_nextId (g.sub _ (inbox ▸ seen))
      exact (rest.added ((List.mem_cons.mp add).resolve_left (by simp))).resolve_right
        ((old.trans_le next.rank).not_ge)
    rcases List.mem_cons.mp add with rfl | after
    · by_contra nz
      have eligible := (rest.snapshot later).1
      rw [Status.record, ite_eq_right nz] at eligible
      exact eligible.2 rfl prior
    · exact ih later after (v.updated_record _ prior)

theorem ordered (leak : Query.compromise x s ∈ qs) (add : Query.add a x j ∈ qs)
    (up : Query.update x i ∈ qs) (seen : j ∈ s) (positive : 0 < i) : j < i := by
  induction run with
  | nil => contradiction
  | @cons v g d z q qs next valid rest ih =>
    rcases List.mem_cons.mp leak with rfl | later
    · have inbox : s = g.inbox x := valid.2
      have old : j < g.rank := lt_nextId (g.sub _ (inbox ▸ seen))
      have zero := (rest.added ((List.mem_cons.mp add).resolve_left (by simp))).resolve_right
        ((old.trans_le next.rank).not_ge)
      exact zero.symm ▸ positive
    rcases List.mem_cons.mp add with rfl | after
    · have atLeast := (rest.rotated ((List.mem_cons.mp up).resolve_left (by simp))).resolve_left
        positive.ne'
      rcases valid with rfl | included
      · exact positive
      · exact included.2.trans_le atLeast
    rcases List.mem_cons.mp up with rfl | behind
    · have changed : (v.record (.update x i)).updated x := by
        rw [Status.record, ite_eq_right positive.ne']
        exact Or.inl rfl
      have zero := rest.earlier later after seen changed
      exact zero.symm ▸ positive
    · exact ih later after behind

end Chain

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
