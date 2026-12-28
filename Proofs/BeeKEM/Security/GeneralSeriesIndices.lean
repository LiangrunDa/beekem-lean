module

public import Proofs.BeeKEM.Security.GeneralSeriesIsolation

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U]

structure CurrentIndex (N : Network U P) (s : View) (x : U) (p : P.PK) (n : Nat) : Prop where
  issued : n ∈ N.issued s x
  key : N.personal x n = some p
  latest : ∀ j ∈ s, (N.msg j).Rotates x → j + 1 ≤ n

namespace CurrentIndex

variable {N : Network U P} {s : View} {x : U} {p : P.PK} {n i : Nat}
    {K : Keys P} {ops : Nat → Action U P}

theorem of_leaf (closed : N.dag.Closed s) (honest : N.Honest K ops s)
    (leaf : (N.materialize s).key x = some p) :
    ∃ n, CurrentIndex N s x p n := by
  classical
  let updates := s.filter fun j ↦ (N.msg j).Rotates x
  suffices ∃ b, N.Bound s x b ∧ ∀ j ∈ updates, j + 1 ≤ b by
    obtain ⟨b, bound, max⟩ := this
    obtain ⟨idx, actual, le, personal⟩ := Network.issued_origin
      (Network.key_origin closed honest bound leaf) (Finset.Subset.refl _)
    exact ⟨idx, actual, personal, fun j hj rot ↦
      (max j (Finset.mem_filter.mpr ⟨hj, rot⟩)).trans le⟩
  by_cases present : updates.Nonempty
  · obtain ⟨hi, hr⟩ := Finset.mem_filter.mp (updates.max'_mem present)
    exact ⟨updates.max' present + 1, .inr ⟨_, hi, rfl, hr⟩,
      fun j hj ↦ Nat.succ_le_succ (updates.le_max' _ hj)⟩
  · exact ⟨0, .inl rfl, fun j hj ↦ False.elim (present ⟨j, hj⟩)⟩

theorem before (h : CurrentIndex N (N.dag.past i) x p n) (other : ¬ (N.msg i).Rotates x) :
    CurrentIndex N (N.dag.atEvent i) x p n := by
  refine ⟨issued_subset N x (Finset.subset_insert _ _) h.issued, h.key, ?_⟩
  intro j hj rot
  rcases Finset.mem_insert.mp hj with rfl | old
  · exact (other rot).elim
  · exact h.latest j old rot

theorem rotation {u : U} {m : Patch P} {ds : List P.PK}
    (msg : N.msg i = .update u m ds) :
    CurrentIndex N (N.dag.atEvent i) u m.personal (i + 1) := by
  refine ⟨issued_succ_iff.mpr ⟨Finset.mem_insert_self .., .inr (by rw [msg]; rfl)⟩, ?_, ?_⟩
  · simp [Network.personal, msg, Message.fresh]
  · intro j hj _
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact le_rfl
    · exact Nat.succ_le_succ (N.dag.ranked old).le

end CurrentIndex

namespace Live.Series

open SingleChallenge IdealSecret

variable {n : Nat} {Ω : Type} (D : Data Bool Ω P n)
  (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {tail : Fork.Tail P n} {e ctr : Nat} {u a : Bool} {peer : P.PK} {τ : Tape P}

theorem separated_indices (ok : PolicyOpen tail)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log)
    (key : let N := (D.controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past e)).key (!u) = some peer)
    (prior : PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u) :
    let y := D.controller.final (player tail) k w ω
    let qs := (D.controller.source.game.run (player tail) k w ω).log
    ∃ index, CurrentIndex y.net (y.net.dag.past e) (!u) peer index ∧
      ∀ x s, Query.compromise x s ∈ qs → ∀ j ∈ (Retention.last k).keep (y.net.issued s x),
        (x, j) ≠ (u, e + 1) ∧ (x, j) ≠ (!u, index) := by
  let y := D.controller.final (player tail) k w ω
  let t := D.controller.source.game.run (player tail) k w ω
  have safe' : BeePred y.net.dag k t.log := by
    rw [D.controller.final_graph]
    exact safe
  have msg := (y.honest e present).2
  rw [up, Action.send] at msg
  have sub := y.net.dag.event_subset y.closed present
  have author := CurrentIndex.rotation msg
  obtain ⟨index, other⟩ := CurrentIndex.of_leaf (y.net.dag.past_closed e)
    (fun i hi ↦ y.honest i (y.closed e present hi)) key
  have next := other.before (by rw [msg, Message.Rotates]; simp)
  refine ⟨index, other, ?_⟩
  intro x s hx j kept
  have record := archive_record D k ω w ok hx
  constructor
  · intro eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact record.not_kept safe' hc sub author.issued author.latest
      (fun _ ↦ .inl ⟨_, Finset.mem_insert_self .., by rw [msg]; rfl⟩) kept
  · intro eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact record.not_kept safe' hc sub next.issued next.latest (fun pos ↦
      (prior s hx pos).imp_left fun ⟨i, hi, rot⟩ ↦
        ⟨i, Finset.mem_insert_of_mem hi, rot⟩) kept

end Live.Series
end Proofs.BeeKEM.Security
