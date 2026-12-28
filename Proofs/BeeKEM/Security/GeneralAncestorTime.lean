module

public import Proofs.BeeKEM.Security.GeneralEarlyCut

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all s : View} {u x : U} {τ : Tape P} {p : P.PK}
  {idx c r i j : Nat}

namespace Live.Archive

def Refreshed (N : Network U P) (s : View) (x : U) (r : Nat) : Prop :=
  ∃ j ∈ s, r < j ∧ (N.msg j).Rotates x ∧ ∀ i ∈ s, (N.msg i).Adds x → i < j

theorem Refreshed.of_earlier (early : EarlierAdds N s x r)
    (seen : j ∈ s) (late : r < j) (rot : (N.msg j).Rotates x) : Refreshed N s x r :=
  ⟨j, seen, late, rot, fun i hi add ↦ early i hi add j seen late rot⟩

variable [DecidableEq U]

theorem Refreshed.after (warm : Refreshed N s x r)
    (cur : CurrentIndex N s x p idx) :
    ∃ i ∈ s, r < i ∧ (N.msg i).Rotates x ∧ entry N idx = some i := by
  obtain ⟨j, hj, late, rot, adds⟩ := warm
  have bound := cur.latest j hj rot
  cases idx with
  | zero => omega
  | succ i =>
    obtain ⟨hi, add | up⟩ := issued_succ_iff.mp cur.issued
    · exact ((adds i hi add).not_ge (Nat.le_of_succ_le_succ bound)).elim
    refine ⟨i, hi, late.trans_le (Nat.le_of_succ_le_succ bound), up, ?_⟩
    cases eq : N.msg i <;> simp [eq, Message.Rotates, entry, Network.isUpdate] at up ⊢

def LeafInput (t : Tree U P) (u : U) (τ : Tape P) (j : Nat) (x : U) : Prop :=
  (x = u ∧ j = 0) ∨ (x ≠ u ∧ ∃ p, t.key x = some p ∧ p ∈ layerPeers t u τ j)

def RecentInputs (N : Network U P) (ops : Nat → Action U P) (all : View)
    (c : Nat) (x : U) (r : Nat) : Prop :=
  ∀ i ∈ N.dag.atEvent c, ∀ a σ, ops i = .update a σ →
    let t := N.materialize (N.dag.past i)
    ∀ j < t.depth, Ancestor N ops all (pathSlot a i t.depth (j+1)) (.layer c 0) →
      LeafInput t a σ j x → Refreshed N (N.dag.atEvent i) x r

end Live.Archive

open Live.Archive

variable [DecidableEq U]

theorem Ancestor.personal_input
    (path : Ancestor N ops all (.person x idx) (.layer c 0))
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hc : c ∈ all) (up : ops c = .update u τ) :
    ∃ i ∈ N.dag.atEvent c, ∃ a σ, ops i = .update a σ ∧
      let t := N.materialize (N.dag.past i)
      ∃ j < t.depth, Ancestor N ops all (pathSlot a i t.depth (j+1)) (.layer c 0) ∧
        LeafInput t a σ j x ∧ ∃ p, CurrentIndex N (N.dag.atEvent i) x p idx := by
  rcases path.cases_head with eq | ⟨_, edge, rest⟩
  · contradiction
  obtain ⟨i, hi, a, σ, row, j, lt, rfl, input⟩ := edge
  have mem : i ∈ N.dag.atEvent c := by
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)] at rest
    exact (Ancestor.expand rest closed honest hc up).1
  let t := N.materialize (N.dag.past i)
  have both : LeafInput t a σ j x ∧ ∃ p, PathOrigin N i a σ p (.person x idx) := by
    rcases input with eq | ⟨p, hp, src, _⟩
    · refine ⟨.inl ?_, σ.key j, .inl ⟨j, lt.le, rfl, eq⟩⟩
      cases j with
      | zero => exact ⟨(Slot.person.inj eq).1, rfl⟩
      | succ j => simp [pathSlot] at eq
    · exact ⟨.inr ⟨src.1, p, src.2.1, hp⟩, p, .inr ⟨j, lt, hp, src⟩⟩
  obtain ⟨leaf, p, src⟩ := both
  exact ⟨i, mem, a, σ, row, j, lt, rest, leaf, p, (path_index src honest hi row).1⟩

namespace Live.Archive

theorem RecentInputs.after (recent : RecentInputs N ops all c x r)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hc : c ∈ all) (up : ops c = .update u τ)
    (path : Ancestor N ops all (.person x idx) (.layer c 0)) :
    ∃ i ∈ N.dag.atEvent c, r < i ∧ (N.msg i).Rotates x ∧ entry N idx = some i := by
  obtain ⟨i, hi, a, σ, row, j, lt, rest, leaf, _, cur⟩ :=
    Ancestor.personal_input path closed honest hc up
  obtain ⟨m, mem, more⟩ := (recent i hi a σ row j lt rest leaf).after cur
  exact ⟨m, N.dag.event_subset (N.dag.event_closed c) hi mem, more⟩

end Live.Archive

end Proofs.BeeKEM.Security
