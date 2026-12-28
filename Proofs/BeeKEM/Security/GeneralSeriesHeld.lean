module

public import Proofs.BeeKEM.Security.GeneralSeriesRegister

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n q : Nat} {Ω : Type} (D : Data Bool Ω P n)
  (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {tail : Fork.Tail P n} {e ctr : Nat} {u a : Bool} {peer : P.PK} {τ : Tape P}

theorem held_sources (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) q)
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
    let init := D.initial ω.1
    let leaf := personal D ω.1
    ∃ j < e, Registered init leaf y.net (y.net.dag.past e) (!u) j peer ∧
      ∀ x z, (x, z) ∈ snapshots D k ω w (player tail) → ∀ p ∈ z.held.map Prod.fst,
        ∃ i ≤ q, Registered init leaf y.net z.seen x i p ∧ (x, i) ≠ (u, e) ∧ (x, i) ≠ (!u, j) := by
  let y := D.controller.final (player tail) k w ω
  obtain ⟨peerIndex, current, away⟩ := separated_indices D k ω w ok safe present up hc key prior
  have ledger := final_ledger_open D k ω w ok
  have pos : 0 < e := (D.numbered.present _ _ present).1
  obtain ⟨peerNum, peerSource⟩ :=
    ledger.register (y.closed e present) current.issued current.key
  refine ⟨entryNumber peerIndex, peerSource.before pos, peerSource, ?_⟩
  intro x z answer p mem
  obtain ⟨wallet, record⟩ := snapshot_recorded D k ω w ok answer
  obtain ⟨⟨r, sk⟩, held, rfl⟩ := List.mem_map.mp mem
  obtain ⟨idx, kept, personalKey⟩ := List.mem_filterMap.mp ((wallet.member r sk).mp held).1
  obtain ⟨slot, source⟩ := ledger.register wallet.subset (issued_of_kept kept) personalKey
  have bound : ∀ i ∈ z.seen, i ≤ q := fun i hi ↦
    D.numbered.operation_le queries k ω w i (wallet.subset hi)
  obtain ⟨otherAuthor, otherPeer⟩ := away x z.seen record.logged idx kept
  refine ⟨_, source.bound bound, source, ?_, ?_⟩
  · intro eq
    obtain ⟨same, address⟩ := Prod.mk.inj eq
    apply otherAuthor
    exact Prod.ext same (by rw [slot, address, issueNumber, ite_eq_right pos.ne'])
  · intro eq
    obtain ⟨same, address⟩ := Prod.mk.inj eq
    exact otherPeer (Prod.ext same (by rw [slot, address, same, ← peerNum]))

theorem held_away (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) q)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log)
    (key : let N := (D.controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past e)).key (!u) = some peer)
    (prior : PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u)
    (j : Nat) (matchPeer : peer = if j = 0 then D.initial ω.1 (!u) else personal D ω.1 (!u) j) :
    ∀ x z, (x, z) ∈ snapshots D k ω w (player tail) → ∀ p ∈ z.held.map Prod.fst,
      ∃ i ≤ q, p = (if i = 0 then D.initial ω.1 x else personal D ω.1 x i) ∧
        (x, i) ≠ (u, e) ∧ (x, i) ≠ (!u, j) := by
  obtain ⟨actual, lt, real, sources⟩ := held_sources D k ω w ok queries safe present up hc key prior
  intro x z hz p hp
  obtain ⟨i, le, source, author, other⟩ := sources x z hz p hp
  by_cases eq : (x, i) = (!u, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have bound := D.numbered.operation_le queries k ω w _ present
    refine ⟨actual, lt.le.trans bound, source.value.trans (matchPeer.symm.trans real.value), ?_, ?_⟩
    · exact fun eq ↦ lt.ne (Prod.mk.inj eq).2
    · exact fun eq ↦ other eq.symm
  · exact ⟨i, le, source.value, author, eq⟩

end Proofs.BeeKEM.Security.Live.Series
