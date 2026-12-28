module

public import Proofs.BeeKEM.Security.GeneralRosterExact
public import Proofs.BeeKEM.Security.GeneralSelectEntries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

variable {P : Suite} {Ω : Type} {n d : Nat} {v : BeeKEM.Sample (User m) P}

def Ordered (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ i ∈ v.seen, ∀ j ∈ v.seen, i < j →
    (v.ops i).author = (v.ops j).author → i ∈ v.net.dag.past j

theorem state_ordered (D : Data (User m) Ω P n) (st : State (User m) Ω P) :
    Ordered (D.sample st) := by
  rcases st with ⟨ω, _|g⟩
  · exact fun i hi ↦ (Finset.notMem_empty i hi).elim
  · exact g.ordered

theorem sole (aligned : Roster.Aligned v g qs) (seen : e ∈ v.seen)
    (none : ∀ j ∈ v.net.dag.past e, ∀ a b, Query.add a b j ∉ qs) :
    (v.ops e).author = v.net.creator := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    have live : (v.net.materialize (v.net.dag.past e)).Member (v.ops e).author := by
      have ok := (v.honest e seen).1
      cases act : v.ops e <;> rw [act] at ok
      · exact ok.1
      · exact ok.1
      · exact ok
    obtain ⟨p, leaf⟩ := live
    have sub := v.closed e seen
    rcases Network.key_origin (K := v.keys) (ops := v.ops) (v.net.dag.past_closed e)
        (fun i hi ↦ v.honest i (sub hi)) (Or.inl rfl) leaf with
      ⟨_, h, _⟩ | ⟨j, prev, _, fresh⟩
    · exact h
    rw [(v.honest j (sub prev)).2] at fresh
    cases act : v.ops j with
    | add a b p =>
      exact (none j prev a b (Roster.add_log.mp
        ((aligned.records j (aligned.positive _ (sub prev)) _).mpr
          ⟨sub prev, by rw [act]; rfl⟩))).elim
    | remove => simp [act, Action.send, Message.fresh] at fresh
    | update a τ =>
      have old := ih j (v.net.dag.ranked prev) (sub prev)
        (fun i hi ↦ none i (v.net.dag.trans prev hi))
      rw [act] at old
      simp [act, Action.send, Message.fresh] at fresh
      exact fresh.1.symm.trans old

theorem retained (aligned : Roster.Aligned v g qs) (order : Ordered v) (seen : e ∈ v.seen)
    (first : ∀ j, 0 < j → j < e → ∀ a b, Query.add a b j ∉ qs)
    (later : d ∈ v.seen) (lt : e < d) : e ∈ v.net.dag.past d := by
  have author := sole aligned seen fun j hj ↦
    first j (aligned.positive _ (v.closed e seen hj)) (v.net.dag.ranked hj)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_contra missed
    apply missed
    apply order e seen d later lt
    rw [author]
    apply Eq.symm
    apply sole aligned later
    intro j hj
    have earlier := v.closed d later hj
    rcases lt_trichotomy j e with before | rfl | after
    · exact first _ (aligned.positive j earlier) before
    · exact (missed hj).elim
    · exact (missed (v.net.dag.trans hj
        (ih j (v.net.dag.ranked hj) earlier after))).elim

theorem sent (aligned : Roster.Aligned v g qs) (order : Ordered v)
    (pos : 0 < e) (up : Query.update x e ∈ qs)
    (first : ∀ j, 0 < j → j < e → ∀ a b, Query.add a b j ∉ qs)
    (later : Query.update a d ∈ qs) (le : e ≤ d) (other : x ≠ a) : e ∈ g.past d := by
  obtain ⟨old, τ, eq⟩ := update_of_log aligned pos up
  obtain ⟨new, σ, ne⟩ := update_of_log aligned (pos.trans_le le) later
  rcases le.eq_or_lt with rfl | lt
  · rw [eq] at ne
    exact (other (Action.update.inj ne).1).elim
  rw [← aligned.graph]
  exact retained aligned order old first new lt

end Opening
end Proofs.BeeKEM.Security.Live.Phase
