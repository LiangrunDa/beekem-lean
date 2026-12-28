module

public import Proofs.BeeKEM.Security.Snapshot

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite}

structure ArchiveRecord (N : Network U P) (all : View) (qs : List (Query U))
    (x : U) (s : View) : Prop where
  logged : Query.compromise x s ∈ qs
  subset : s ⊆ all
  closed : N.dag.Closed s
  records : RecordsRotations N qs all
  ordered : OrderedRotations N.dag qs x
  initBefore : ∀ i j, i ∈ all → j ∈ all → (N.msg i).Adds x → (N.msg j).Rotates x → i < j

def UpdatedAt (N : Network U P) (v : View) (x : U) : Prop :=
  ∃ j ∈ v, (N.msg j).Rotates x

namespace ArchiveRecord

variable {N : Network U P} {all s : View} {qs : List (Query U)} {x y a : U}
  {k c ctr n : Nat} {p : P.PK} {ops : Nat → Action U P} {K : Keys P}

theorem of_snapshots (snap : Snapshots N qs all) (h : Query.compromise x s ∈ qs) :
    ArchiveRecord N all qs x s :=
  ⟨h, snap.subset x s h, snap.closed x s h, snap.records, snap.ordered x, snap.initBefore x⟩

variable (record : ArchiveRecord N all qs x s)
include record

theorem history : RecordsRotations N qs s := fun j hj ↦ record.records j (record.subset hj)

variable [DecidableEq U]

theorem initial (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (sub : N.dag.atEvent c ⊆ all) (kept : n ∈ (Retention.last k).keep (N.issued s x))
    (early : ∀ j ∈ all, (N.msg j).Rotates x → n < j + 1)
    (seen : ∃ i ∈ s, IsUpdate qs i) : UpdatedAt N (N.dag.atEvent c) x := by
  obtain ⟨i, hi, hu⟩ := seen
  obtain ⟨o, ho, _⟩ := ctou_covers (g := N.dag) hi hu
  have small := (mem_newest (issued_of_kept kept)).mp kept
  have short (pos : 0 < k) (f : Fin k → Nat) (chain : UpdateChain N.dag qs x f)
      (last : f ⟨k - 1, by omega⟩ ∈ N.dag.atEvent o) : False :=
    small.not_ge (chain.many_issued record.closed record.history (ctou_seen ho).1
      pos last (fun j hj ↦ early j (record.subset hj)))
  rcases safe a ctr c hc x s record.logged o ho with fsu | pcs | cfs
  · obtain ⟨pos, f, chain, _, last⟩ := fsu
    exact (short pos f chain last).elim
  · obtain ⟨j, hj, _, before⟩ := pcs
    exact ⟨j, before, (record.records j (sub before) x).mp hj⟩
  · obtain ⟨pos, f, chain, last, _⟩ := cfs
    exact (short pos f chain last).elim

theorem not_kept (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (sub : N.dag.atEvent c ⊆ all) (issued : n ∈ N.issued (N.dag.atEvent c) x)
    (current : ∀ j ∈ N.dag.atEvent c, (N.msg j).Rotates x → j + 1 ≤ n)
    (prior : 0 < k → UpdatedAt N (N.dag.atEvent c) x ∨ ∃ i ∈ s, IsUpdate qs i) :
    n ∉ (Retention.last k).keep (N.issued s x) := by
  intro kept
  have pos : 0 < k := Nat.zero_le _ |>.trans_lt
    ((mem_newest (issued_of_kept kept)).mp kept)
  have initial_case (early : ∀ j ∈ all, (N.msg j).Rotates x → n < j + 1) : False := by
    obtain ⟨j, hj, rot⟩ := (prior pos).elim id (record.initial safe hc sub kept early)
    exact (early _ (sub hj) rot).not_ge (current _ hj rot)
  cases n with
  | zero => exact initial_case (fun _ _ _ ↦ Nat.zero_lt_succ _)
  | succ i =>
    obtain ⟨hi, add | rot⟩ := issued_succ_iff.mp issued
    · exact initial_case (fun j hj hr ↦ Nat.succ_lt_succ (record.initBefore i j (sub hi) hj add hr))
    have his := (issued_succ_iff.mp (issued_of_kept kept)).1
    have hr := mem_rotations.mpr ⟨his, (record.history i his x).mpr rot⟩
    obtain ⟨j, hj, lt, before⟩ :=
      safe.retained_successor record.closed record.ordered hc record.logged record.history hr kept hi
    have after := current j before ((record.records j (sub before) x).mp hj)
    exact (N.dag.ranked lt).not_ge (Nat.le_of_succ_le_succ after)

theorem not_archived (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (sub : N.dag.atEvent c ⊆ all) (honest : N.Honest K ops (N.dag.atEvent c))
    (fresh : DistinctPersonal N all) (leaf : (N.materialize (N.dag.atEvent c)).key y = some p)
    (prior : 0 < k → x = y → UpdatedAt N (N.dag.atEvent c) y ∨ ∃ i ∈ s, IsUpdate qs i) :
    p ∉ N.archive s x (.last k) := by
  intro exposed
  obtain ⟨idx, kept, key⟩ := List.mem_filterMap.mp exposed
  have owned := issued_subset N x record.subset (issued_of_kept kept)
  have source {b} (bound : N.Bound (N.dag.atEvent c) y b) :
      x = y ∧ idx ∈ N.issued (N.dag.atEvent c) y ∧ b ≤ idx := by
    obtain ⟨j, hj, le, he⟩ := Network.issued_origin
      (Network.key_origin (N.dag.event_closed c) honest bound leaf) (Finset.Subset.refl _)
    obtain ⟨eq, rfl⟩ := fresh x y idx j p owned (issued_subset N y sub hj) key he
    exact ⟨eq, hj, le⟩
  obtain ⟨rfl, incl, _⟩ := source (b := 0) (.inl rfl)
  exact record.not_kept safe hc sub incl (fun j hj rot ↦
    (source (b := j + 1) (.inr ⟨j, hj, rfl, rot⟩)).2.2) (fun pos ↦ prior pos rfl) kept

end ArchiveRecord

end Proofs.BeeKEM.Security
