module

public import Proofs.BeeKEM.Security.GeneralSeriesSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open SingleChallenge IdealSecret

variable {P : Suite} {n q : Nat} {Ω : Type}

namespace Series

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {tail : Fork.Tail P n} {e ctr : Nat} {u a : Bool} {τ : Tape P}

theorem peerReady_iff (ok : PolicyOpen tail) :
    let y := D.controller.final (player tail) k w ω
    let qs := (D.controller.source.game.run (player tail) k w ω).log
    PeerReady y.net qs k e u ↔
      (0 < k → Query.compromise (!u) {1} ∈ qs → UpdatedAt y.net (y.net.dag.past e) (!u)) := by
  have ledger := final_ledger_open D k ω w ok
  have records := rotations_open D k ω w ok
  constructor
  · intro prior pos initial
    apply (prior _ initial pos).resolve_right
    rintro ⟨i, hi, x, rot⟩
    obtain rfl := Finset.mem_singleton.mp hi
    have impossible := (records 1 ledger.invited x).mp rot
    rw [ledger.invitation] at impossible
    contradiction
  · intro update s hx pos
    by_cases early : s = {1}
    · exact .inl (update pos (early ▸ hx))
    obtain ⟨z, mem, rfl⟩ := (snapshots_iff D k ω w _ _ _).mp hx
    have wallet := (recorded D k ω w ok).wallet _ _ mem
    have existsOther : ∃ i ∈ z.seen, i ≠ 1 := by
      by_contra! none
      exact early (Finset.Subset.antisymm (fun i hi ↦ Finset.mem_singleton.mpr (none i hi))
        (Finset.singleton_subset_iff.mpr wallet.invited))
    obtain ⟨i, hi, ne⟩ := existsOther
    have present := wallet.subset hi
    obtain ⟨_, x, path, ds, msg, _⟩ := ledger.updates i present ne
    exact .inr ⟨i, hi, x, (records i present x).mpr (by rw [msg]; rfl)⟩

theorem held_without_author (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) q)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log) :
    ∀ x z, (x, z) ∈ snapshots D k ω w (player tail) → ∀ p ∈ z.held.map Prod.fst,
      ∃ i ≤ q, p = (if i = 0 then D.initial ω.1 x else personal D ω.1 x i) ∧
        (x, i) ≠ (u, e) := by
  let y := D.controller.final (player tail) k w ω
  let t := D.controller.source.game.run (player tail) k w ω
  have safe' : BeePred y.net.dag k t.log := by
    rw [D.controller.final_graph]
    exact safe
  have msg := (y.honest e present).2
  rw [up, Action.send] at msg
  have sub := y.net.dag.event_subset y.closed present
  have author := CurrentIndex.rotation msg
  have ledger := final_ledger_open D k ω w ok
  have pos : 0 < e := (D.numbered.present _ _ present).1
  intro x z answer p mem
  obtain ⟨wallet, record⟩ := snapshot_recorded D k ω w ok answer
  obtain ⟨⟨r, sk⟩, held, rfl⟩ := List.mem_map.mp mem
  obtain ⟨idx, kept, personalKey⟩ := List.mem_filterMap.mp ((wallet.member r sk).mp held).1
  obtain ⟨slot, source⟩ := ledger.register wallet.subset (issued_of_kept kept) personalKey
  have bound : ∀ i ∈ z.seen, i ≤ q := fun i hi ↦
    D.numbered.operation_le queries k ω w i (wallet.subset hi)
  refine ⟨_, source.bound bound, source.value, ?_⟩
  intro eq
  obtain ⟨rfl, address⟩ := Prod.mk.inj eq
  rw [address, issueNumber, ite_eq_right pos.ne'] at slot
  rw [slot] at kept
  exact record.not_kept safe' hc sub author.issued author.latest
    (fun _ ↦ .inl ⟨_, Finset.mem_insert_self .., by rw [msg]; rfl⟩) kept

end Series

namespace Repeated

open Series

variable (K : Keys P) (encode : P.SK ↪ Bits n)
    (k : Nat) (ω : Coins (Draw P q) (Bits n)) (w : Nat → Bool)
    {tail : Fork.Tail P n} {i : Slot q} {u a : Bool} {ctr : Nat} {τ : Tape P}

theorem held_entry_initial (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) (q + 1))
    (safe : let t := (generate q K encode).controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (present : i.val + 1 ∈ ((generate q K encode).controller.final (player tail) k w ω).seen)
    (up : ((generate q K encode).controller.final (player tail) k w ω).ops (i.val + 1) =
      .update u τ)
    (hc : Query.challenge a ctr (i.val + 1) ∈
      ((generate q K encode).controller.source.game.run (player tail) k w ω).log)
    (r : Earlier i)
    (other : let N := ((generate q K encode).controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past (i.val + 1))).key (!u) = some (peers ω.1 u i r))
    (prior : r.val = 0 → let D := (generate q K encode).controller
      PeerReady (D.final (player tail) k w ω).net
        (D.source.game.run (player tail) k w ω).log k (i.val + 1) u) :
    ∀ x z, (x, z) ∈ snapshots (generate q K encode) k ω w (player tail) →
      ∀ p ∈ z.held.map Prod.fst, ∃ j : Entry q, p = key ω.1 x j ∧
        (x, j) ≠ (u, i.succ) ∧ (x, j) ≠ (!u, early i r) := by
  let D := generate q K encode
  let y := D.controller.final (player tail) k w ω
  let qs := (D.controller.source.game.run (player tail) k w ω).log
  by_cases ready : PeerReady y.net qs k (i.val + 1) u
  · exact held_entry K encode k ω w ok queries safe present up hc r other ready
  have positive : r.val ≠ 0 := mt prior ready
  have initial : peers ω.1 u i r = key ω.1 (!u) 0 := by
    obtain ⟨idx, current⟩ := CurrentIndex.of_leaf (y.net.dag.past_closed (i.val + 1))
      (fun j hj ↦ y.honest j (y.closed _ present hj)) other
    have ledger := final_ledger_open D k ω w ok
    have source := (ledger.register (y.closed _ present) current.issued current.key).2
    rcases source with ⟨_, first⟩ | ⟨seen, _, rot, _⟩
    · exact first
    · exact (ready (PeerReady.of_rotation ⟨_, seen, rot⟩)).elim
  intro x z hz p hp
  obtain ⟨m, le, eq, away⟩ := held_without_author D k ω w ok queries safe present up hc x z hz p hp
  let j : Entry q := ⟨m, Nat.lt_succ_of_le le⟩
  have pk := eq.trans (entry_key K encode ω.1 x j).symm
  by_cases hit : (x, j) = (!u, early i r)
  · obtain ⟨same, index⟩ := Prod.mk.inj hit
    subst x
    rw [index] at pk
    refine ⟨0, pk.trans initial, ?_, ?_⟩
    · exact fun eq ↦ Fin.succ_ne_zero i (Prod.mk.inj eq).2.symm
    · exact fun eq ↦ positive (congrArg Fin.val (Prod.mk.inj eq).2.symm)
  · refine ⟨j, pk, ?_, hit⟩
    exact fun same ↦ away (congrArg (fun p : Bool × Entry q ↦ (p.1, p.2.val)) same)

theorem given_of_entries_initial {t : Nat → Bits n} {dummy z : Bits n}
    {out : Public.Root Bool P → Bits n} {give : Bool → P.PK → Bool}
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) (q + 1))
    (safe : let tr := (generate q K encode).controller.source.game.run (player tail) k w ω
      BeePred tr.dag k tr.log)
    (present : i.val + 1 ∈ ((generate q K encode).controller.final (player tail) k w ω).seen)
    (up : ((generate q K encode).controller.final (player tail) k w ω).ops (i.val + 1) =
      .update u τ)
    (hc : Query.challenge a ctr (i.val + 1) ∈
      ((generate q K encode).controller.source.game.run (player tail) k w ω).log)
    (r : Earlier i)
    (other : let N := ((generate q K encode).controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past (i.val + 1))).key (!u) = some (peers ω.1 u i r))
    (prior : let D := (generate q K encode).controller
      let N := (D.final (player tail) k w ω).net
      r.val = 0 → 0 < k →
        Query.compromise (!u) {1} ∈ (D.source.game.run (player tail) k w ω).log →
        UpdatedAt N (N.dag.past (i.val + 1)) (!u))
    (same : (generate q K encode).LinesUp k i.val t dummy z out ω w (player tail))
    (available : ∀ x j, (x, j) ≠ (u, i.succ) → (x, j) ≠ (!u, early i r) →
      give x (key ω.1 x j) = true) :
    Public.Given (P := P) give (((generate q K encode).publicInputs ω.1).wallets
      k i.val t dummy z out (player tail)) := by
  apply same.given
  intro x snap hs p hp
  obtain ⟨j, rfl, away, otherKey⟩ :=
    held_entry_initial K encode k ω w ok queries safe present up hc r other
      (fun zero ↦ (peerReady_iff (generate q K encode) k ω w ok).mpr (prior zero)) x snap hs p hp
  exact available x j away otherKey

end Repeated
end Proofs.BeeKEM.Security.Live
