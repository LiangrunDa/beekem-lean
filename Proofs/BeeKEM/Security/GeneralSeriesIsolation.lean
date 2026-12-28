module

public import Proofs.BeeKEM.Security.GeneralSeriesRecord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

open SingleChallenge IdealSecret

variable {P : Suite} {n : Nat} {Ω : Type}

structure Excluded (y : Sample Bool P) (k : Nat) (qs : List (Query Bool))
    (zs : List (Bool × Snapshot Bool P)) (p : P.PK) : Prop where
  archive : ¬ Exposed y.net qs k p
  reply : ∀ x z, (x, z) ∈ zs → p ∉ z.held.map Prod.fst

def PeerReady (N : Network Bool P) (qs : List (Query Bool)) (k e : Nat) (u : Bool) : Prop :=
  ∀ s, Query.compromise (!u) s ∈ qs → 0 < k →
    UpdatedAt N (N.dag.past e) (!u) ∨ ∃ i ∈ s, IsUpdate qs i

variable {N : Network Bool P} {qs : List (Query Bool)} {k e : Nat} {u x : Bool}

theorem PeerReady.of_rotation (h : UpdatedAt N (N.dag.past e) (!u)) :
    PeerReady N qs k e u := fun _ _ _ ↦ .inl h

theorem PeerReady.of_snapshots {s : View} (h : Snapshots N qs s) :
    PeerReady N qs k e u := fun v hv _ ↦ .inr (h.seenUpdate _ v hv)

theorem PeerReady.of_later_event {s : View} {initial : Bool → P.PK}
    {leaf : Bool → Nat → P.PK} (ledger : Ledger initial leaf N s)
    (records : RecordsRotations N qs s)
    (later : ∀ v, Query.compromise (!u) v ∈ qs → 0 < k → ∃ i ∈ v, i ∈ s ∧ i ≠ 1) :
    PeerReady N qs k e u := by
  intro v hv pos
  obtain ⟨i, hi, mem, ne⟩ := later v hv pos
  obtain ⟨_, a, p, ds, msg, _⟩ := ledger.updates i mem ne
  exact .inr ⟨i, hi, a, (records i mem a).mpr (by rw [msg]; rfl)⟩

variable (D : Data Bool Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  {tail : Fork.Tail P n} {a : Bool} {ctr : Nat} {p peer : P.PK} {τ : Tape P}

theorem excluded_of_archive (ok : PolicyOpen tail)
    (no : ¬ Exposed (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k p) :
    Excluded (D.controller.final (player tail) k w ω) k
      (D.controller.source.game.run (player tail) k w ω).log
      (snapshots D k ω w (player tail)) p := by
  refine ⟨no, ?_⟩
  intro x z mem held
  obtain ⟨wallet, log⟩ := snapshot_recorded D k ω w ok mem
  obtain ⟨⟨q, sk⟩, hk, rfl⟩ := List.mem_map.mp held
  exact no ⟨x, z.seen, log.logged, ((wallet.member q sk).mp hk).1⟩

theorem leaf_exclusion (ok : PolicyOpen tail)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (fresh : let y := D.controller.final (player tail) k w ω
      DistinctPersonal y.net y.seen)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log)
    (key : let y := D.controller.final (player tail) k w ω
      (y.net.materialize (y.net.dag.atEvent e)).key x = some p)
    (prior : let y := D.controller.final (player tail) k w ω
      let t := D.controller.source.game.run (player tail) k w ω
      ∀ s, Query.compromise x s ∈ t.log → 0 < k →
        UpdatedAt y.net (y.net.dag.atEvent e) x ∨ ∃ i ∈ s, IsUpdate t.log i) :
    Excluded (D.controller.final (player tail) k w ω) k
      (D.controller.source.game.run (player tail) k w ω).log
      (snapshots D k ω w (player tail)) p := by
  let y := D.controller.final (player tail) k w ω
  let t := D.controller.source.game.run (player tail) k w ω
  have safe' : BeePred y.net.dag k t.log := by
    rw [D.controller.final_graph]
    exact safe
  have sub := y.net.dag.event_subset y.closed present
  apply excluded_of_archive D k ω w ok
  rintro ⟨z, s, hz, exposed⟩
  have record := archive_record D k ω w ok hz
  apply record.not_archived safe' hc sub (fun i hi ↦ y.honest i (sub hi)) fresh key _ exposed
  intro pos eq
  subst z
  exact prior s hz pos

theorem author_exclusion (ok : PolicyOpen tail)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (fresh : let y := D.controller.final (player tail) k w ω
      DistinctPersonal y.net y.seen)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log) :
    Excluded (D.controller.final (player tail) k w ω) k
      (D.controller.source.game.run (player tail) k w ω).log
      (snapshots D k ω w (player tail)) (τ.key 0) := by
  let y := D.controller.final (player tail) k w ω
  obtain ⟨legal, msg⟩ := y.honest e present
  rw [up] at legal msg
  obtain ⟨q, member⟩ := (show (y.net.materialize (y.net.dag.past e)).Member u from legal)
  apply leaf_exclusion D k ω w (x := u) ok safe fresh present hc
  · change (y.net.materialize (y.net.dag.atEvent e)).key u = some (τ.key 0)
    rw [Network.at_event, msg, Action.send, Message.apply, Tree.key_install]
    simp [member, Tree.plan_personal]
  · exact fun _ _ _ ↦ .inl ⟨e, Finset.mem_insert_self .., by rw [msg]; rfl⟩

theorem challenged_exclusion (ok : PolicyOpen tail)
    (safe : let t := D.controller.source.game.run (player tail) k w ω
      BeePred t.dag k t.log)
    (fresh : let y := D.controller.final (player tail) k w ω
      DistinctPersonal y.net y.seen)
    (present : e ∈ (D.controller.final (player tail) k w ω).seen)
    (up : (D.controller.final (player tail) k w ω).ops e = .update u τ)
    (hc : Query.challenge a ctr e ∈ (D.controller.source.game.run (player tail) k w ω).log)
    (key : let N := (D.controller.final (player tail) k w ω).net
      (N.materialize (N.dag.past e)).key (!u) = some peer)
    (prior : PeerReady (D.controller.final (player tail) k w ω).net
      (D.controller.source.game.run (player tail) k w ω).log k e u) :
    let y := D.controller.final (player tail) k w ω
    let qs := (D.controller.source.game.run (player tail) k w ω).log
    let zs := snapshots D k ω w (player tail)
    Excluded y k qs zs (τ.key 0) ∧ Excluded y k qs zs peer := by
  let y := D.controller.final (player tail) k w ω
  refine ⟨author_exclusion D k ω w ok safe fresh present up hc, ?_⟩
  apply leaf_exclusion D k ω w (x := !u) ok safe fresh present hc
  · have msg := (y.honest e present).2
    rw [up] at msg
    change (y.net.materialize (y.net.dag.atEvent e)).key (!u) = some peer
    rw [Network.at_event, msg, Action.send, Message.apply, Tree.key_install,
      ite_eq_right (fun eq ↦ (Bool.not_eq_self u).mp eq.1)]
    exact key
  · intro _ _ s hx pos
    exact (prior s hx pos).imp_left fun ⟨i, hi, rot⟩ ↦
      ⟨i, Finset.mem_insert_of_mem hi, rot⟩

end Proofs.BeeKEM.Security.Live.Series
