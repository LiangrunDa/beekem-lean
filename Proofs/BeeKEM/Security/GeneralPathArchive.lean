module

public import Proofs.BeeKEM.Security.GeneralPathOrigins

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite}

def ArchiveLog (N : Network U P) (all : View) (qs : List (Query U)) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → ArchiveRecord N all qs x s

variable [DecidableEq U]

def PathReady (N : Network U P) (qs : List (Query U)) (k c : Nat) (u : U) : Prop :=
  ∀ x, x ≠ u → (N.materialize (N.dag.past c)).Member x →
    ∀ s, Query.compromise x s ∈ qs → 0 < k →
      UpdatedAt N (N.dag.past c) x ∨ ∃ i ∈ s, IsUpdate qs i

variable {N : Network U P} {K : Keys P} {ops : Nat → Action U P} {all s : View}
  {qs : List (Query U)} {c ctr k idx : Nat} {u x a : U} {τ : Tape P} {p q : P.PK}
  {b : Slot U}

omit [DecidableEq U] in
theorem Snapshots.archiveLog (snap : Snapshots N qs all) : ArchiveLog N all qs :=
  fun _ _ h ↦ ArchiveRecord.of_snapshots snap h

theorem Snapshots.pathReady (snap : Snapshots N qs all) : PathReady N qs k c u :=
  fun x _ _ s h _ ↦ .inr (snap.seenUpdate x s h)

theorem PathOrigin.personal (src : PathOrigin N c u τ p (.person x idx)) :
    (x = u ∧ idx = c + 1 ∧ p = τ.key 0) ∨
    (x ≠ u ∧ (N.materialize (N.dag.past c)).key x = some p ∧
      CurrentIndex N (N.dag.past c) x p idx) := by
  rcases src with ⟨j, _, key, eq⟩ | ⟨_, _, _, peer⟩
  · cases j with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Slot.person.inj eq
      exact .inl ⟨rfl, rfl, key⟩
    | succ j => simp [pathSlot] at eq
  · exact .inr peer

theorem BeePred.kept_off_path (safe : BeePred N.dag k qs)
    (record : ArchiveRecord N all qs x s) (ready : PathReady N qs k c u)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) (hc : Query.challenge a ctr c ∈ qs)
    (kept : idx ∈ (Retention.last k).keep (N.issued s x)) :
    ¬ PathOrigin N c u τ p (.person x idx) := by
  intro src
  have msg := (honest c hi).2
  rw [up, Action.send] at msg
  have sub := N.dag.event_subset closed hi
  rcases src.personal with ⟨rfl, rfl, _⟩ | ⟨ne, key, current⟩
  · have author := CurrentIndex.rotation msg
    exact record.not_kept safe hc sub author.issued author.latest
      (fun _ ↦ .inl ⟨_, Finset.mem_insert_self .., by rw [msg]; rfl⟩) kept
  · have before := current.before (by rw [msg, Message.Rotates]; simp [ne])
    exact record.not_kept safe hc sub before.issued before.latest (fun pos ↦
      (ready x ne ⟨p, key⟩ s record.logged pos).imp_left fun ⟨j, hj, rot⟩ ↦
        ⟨j, Finset.mem_insert_of_mem hj, rot⟩) kept

theorem BeePred.archive_off_path (safe : BeePred N.dag k qs)
    (record : ArchiveRecord N all qs x s) (ready : PathReady N qs k c u)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) (hc : Query.challenge a ctr c ∈ qs)
    (archived : p ∈ N.archive s x (.last k)) :
    ∃ n ∈ (Retention.last k).keep (N.issued s x), IssuedAt N ops all p (.person x n) ∧
      ∀ r, ¬ PathOrigin N c u τ r (.person x n) := by
  obtain ⟨n, kept, key⟩ := List.mem_filterMap.mp archived
  exact ⟨n, kept, ⟨issued_subset N x record.subset (issued_of_kept kept), key⟩,
    fun _ ↦ safe.kept_off_path record ready closed honest hi up hc kept⟩

theorem BeePred.path_disjoint (safe : BeePred N.dag k qs)
    (records : ArchiveLog N all qs) (ready : PathReady N qs k c u)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) (hc : Query.challenge a ctr c ∈ qs)
    (fresh : Fresh N ops all) (src : PathOrigin N c u τ p b) :
    ¬ Exposed N qs k p := by
  rintro ⟨y, t, logged, archived⟩
  obtain ⟨_, _, held, away⟩ :=
    safe.archive_off_path (records y t logged) ready closed honest hi up hc archived
  exact away p (fresh p _ _ (src.issued closed honest hi up) held ▸ src)

theorem IssuedAt.value (hp : IssuedAt N ops all p b) (hq : IssuedAt N ops all q b) :
    p = q := by
  cases b with
  | person _ _ => exact Option.some.inj (hp.2.symm.trans hq.2)
  | layer _ _ =>
    obtain ⟨v, hv, rfl⟩ := hp.2
    obtain ⟨w, hw, rfl⟩ := hq.2
    rw [Option.some.inj (hv.symm.trans hw)]
  | spare _ _ =>
    obtain ⟨_, _, h, _, _, rfl⟩ := hp.2
    obtain ⟨_, _, g, _, _, rfl⟩ := hq.2
    rw [(Action.update.inj (h.symm.trans g)).2]

def PathSelection (N : Network U P) (c : Nat) (u : U) (τ : Tape P)
    (choose : P.PK → Slot U) (slot : Slot U) : Prop :=
  ∃ r d, PathOrigin N c u τ r d ∧ choose r = slot

theorem BeePred.archive_away (safe : BeePred N.dag k qs)
    (record : ArchiveRecord N all qs x s) (ready : PathReady N qs k c u)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hi : c ∈ all) (up : ops c = .update u τ) (hc : Query.challenge a ctr c ∈ qs)
    (choose : P.PK → Slot U)
    (valid : ∀ r d, PathOrigin N c u τ r d → IssuedAt N ops all r (choose r))
    (archived : p ∈ N.archive s x (.last k)) :
    ∃ d, IssuedAt N ops all p d ∧ ¬ PathSelection N c u τ choose d := by
  obtain ⟨n, _, held, away⟩ :=
    safe.archive_off_path record ready closed honest hi up hc archived
  by_cases selected : PathSelection N c u τ choose (.person x n)
  · obtain ⟨r, d, src, eq⟩ := selected
    have key := valid r d src
    rw [eq] at key
    obtain rfl := held.value key
    have issued := src.issued closed honest hi up
    refine ⟨d, issued, ?_⟩
    rintro ⟨v, e, origin, he⟩
    have key' := valid v e origin
    rw [he] at key'
    obtain rfl := issued.value key'
    exact away p (he.symm.trans eq ▸ src)
  · exact ⟨_, held, selected⟩

end Proofs.BeeKEM.Security
