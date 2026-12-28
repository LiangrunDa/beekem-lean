module

public import Proofs.BeeKEM.Security.GeneralLiveLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

variable {U : Type} {P : Suite} {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
  {s all : View} {qs : List (Query U)} {i n k c ctr : Nat} {u x a : U}
  {τ : Tape P} {p : P.PK}

def entry (N : Network U P) : Nat → Option Nat
  | 0 => none
  | i+1 => if N.isUpdate i then some i else none

theorem entry_some (h : entry N n = some i) : n = i+1 := by
  cases n with
  | zero => contradiction
  | succ j =>
    rw [entry] at h
    split at h
    · exact congrArg Nat.succ (Option.some.inj h)
    · contradiction

variable [DecidableEq U]

def Retained (N : Network U P) (s : View) (x : U) (k : Nat) (key : Option Nat) : Prop :=
  (key = none ∧ N.issued s x = ∅ ∧ 0 < k) ∨
    ∃ j ∈ (Retention.last k).keep (N.issued s x), entry N j = key

theorem entry_early (enrolled : EnrolledFirst N all x) (sub : s ⊆ all)
    (issued : n ∈ N.issued s x) (initial : entry N n = none) :
    ∀ j ∈ all, (N.msg j).Rotates x → n < j + 1 := by
  intro j hj rot
  cases n with
  | zero => exact Nat.succ_pos _
  | succ i =>
    obtain ⟨hi, add | up⟩ := issued_succ_iff.mp issued
    · exact Nat.succ_lt_succ (enrolled i j (sub hi) hj add rot)
    · cases eq : N.msg i <;> simp [eq, Message.Rotates, entry, Network.isUpdate] at up initial

theorem Retained.small (h : Retained N s x k none)
    (enrolled : EnrolledFirst N all x) (sub : s ⊆ all) :
    ∃ n, ((N.issued s x).filter (n < ·)).card < k ∧
      ∀ j ∈ s, (N.msg j).Rotates x → n < j+1 := by
  rcases h with ⟨_, empty, pos⟩ | ⟨idx, kept, init⟩
  · exact ⟨0, by simpa [empty] using pos, fun _ _ _ ↦ Nat.succ_pos _⟩
  · have issued := issued_of_kept kept
    exact ⟨idx, (mem_newest issued).mp kept, fun j hj ↦
      entry_early enrolled sub issued init j (sub hj)⟩

theorem Retained.initial_rotation (h : Retained N s x k none)
    (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (hc : Query.challenge a ctr c ∈ qs) (sub : N.dag.atEvent c ⊆ all)
    (prior : 0 < k → UpdatedAt N (N.dag.atEvent c) x ∨ ∃ i ∈ s, IsUpdate qs i) :
    UpdatedAt N (N.dag.atEvent c) x := by
  obtain ⟨_, small, early⟩ := h.small record.initBefore record.subset
  rcases prior (Nat.zero_le _ |>.trans_lt small) with done | ⟨i, hi, hu⟩
  · exact done
  obtain ⟨o, ho, _⟩ := ctou_covers (g := N.dag) hi hu
  have short (pos : 0 < k) (f : Fin k → Nat) (chain : UpdateChain N.dag qs x f)
      (last : f ⟨k - 1, by omega⟩ ∈ N.dag.atEvent o) : False :=
    small.not_ge (chain.many_issued record.closed record.history (ctou_seen ho).1 pos last early)
  rcases safe a ctr c hc x s record.logged o ho with fsu | pcs | cfs
  · obtain ⟨pos, f, chain, _, last⟩ := fsu
    exact (short pos f chain last).elim
  · obtain ⟨j, hj, _, before⟩ := pcs
    exact ⟨j, before, (record.records j (sub before) x).mp hj⟩
  · obtain ⟨pos, f, chain, last, _⟩ := cfs
    exact (short pos f chain last).elim

theorem Retained.not_current (h : Retained N s x k (entry N n))
    (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (hc : Query.challenge a ctr c ∈ qs) (sub : N.dag.atEvent c ⊆ all)
    (current : CurrentIndex N (N.dag.atEvent c) x p n)
    (prior : 0 < k → UpdatedAt N (N.dag.atEvent c) x ∨ ∃ i ∈ s, IsUpdate qs i) : False := by
  cases eq : entry N n with
  | none =>
    rw [eq] at h
    obtain ⟨j, hj, rot⟩ := h.initial_rotation safe record hc sub prior
    exact (entry_early record.initBefore sub current.issued eq j (sub hj) rot).not_ge
      (current.latest j hj rot)
  | some i =>
    rw [eq] at h
    rcases h with ⟨absurd, _⟩ | ⟨j, kept, same⟩
    · contradiction
    have nr := record.not_kept safe hc sub current.issued current.latest prior
    exact nr ((entry_some same).trans (entry_some eq).symm ▸ kept)

theorem path_index (src : PathOrigin N c u τ p (.person x n))
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ) :
    CurrentIndex N (N.dag.atEvent c) x p n ∧
      (UpdatedAt N (N.dag.atEvent c) x ∨
        (x ≠ u ∧ (N.materialize (N.dag.past c)).Member x)) := by
  have msg := (honest c hi).2
  rw [up, Action.send] at msg
  rcases src.personal with ⟨rfl, rfl, rfl⟩ | ⟨ne, key, current⟩
  · have index := CurrentIndex.rotation msg
    rw [Tree.plan_personal] at index
    exact ⟨index, .inl ⟨_, Finset.mem_insert_self .., by rw [msg]; rfl⟩⟩
  · exact ⟨current.before (by rw [msg, Message.Rotates]; exact ne), .inr ⟨ne, _, key⟩⟩

theorem Retained.off_path (h : Retained N s x k (entry N n))
    (safe : BeePred N.dag k qs) (record : ArchiveRecord N all qs x s)
    (ready : PathReady N qs k c u) (closed : N.dag.Closed all)
    (honest : N.Honest K ops all) (hi : c ∈ all) (up : ops c = .update u τ)
    (hc : Query.challenge a ctr c ∈ qs) :
    ¬ PathOrigin N c u τ p (.person x n) := by
  intro src
  obtain ⟨current, before⟩ := path_index src honest hi up
  apply h.not_current safe record hc (N.dag.event_subset closed hi) current
  intro pos
  rcases before with rot | ⟨ne, live⟩
  · exact .inl rot
  · exact (ready x ne live s record.logged pos).imp_left fun ⟨j, hj, rot⟩ ↦
      ⟨j, Finset.mem_insert_of_mem hj, rot⟩

end Proofs.BeeKEM.Security.Live.Archive
