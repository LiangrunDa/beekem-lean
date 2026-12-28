module

public import Proofs.BeeKEM.Security.GeneralLiveIsolation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

variable {U : Type} {P : Suite} {N : Network U P} {s all : View} {qs : List (Query U)}
  {i c k ctr idx : Nat} {a x : U} {g : DAG}

def Advanced (g : DAG) (qs : List (Query U)) (k c : Nat) (s : View) : Prop :=
  0 < k → ∃ i ∈ s, IsUpdate qs i ∧ i ∉ g.past c

theorem Advanced.received (seen : c ∈ s) (up : IsUpdate qs c) :
    Advanced g qs k c s := fun _ ↦ ⟨c, seen, up, g.not_past c⟩

theorem Advanced.successor (h : Advanced g qs k c s) (pos : 0 < k) :
    ∃ o ∈ ctou g qs s, o ∉ g.past c := by
  obtain ⟨i, hi, up, never⟩ := h pos
  obtain ⟨o, ho, sub⟩ := ctou_covers (g := g) hi up
  exact ⟨o, ho, fun old ↦ never (before_of_at_before sub old)⟩

theorem Advanced.chain (h : Advanced N.dag qs k c s) (safe : BeePred N.dag k qs)
    (hc : Query.challenge a ctr c ∈ qs) (record : ArchiveRecord N all qs x s) (pos : 0 < k) :
    ∃ o ∈ s, ∃ f : Fin k → Nat, UpdateChain N.dag qs x f ∧
      f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o ∧
      ∀ i ∈ N.dag.atEvent c, Query.update x i ∈ qs → i ∈ N.dag.past (f ⟨0, pos⟩) := by
  obtain ⟨o, ho, never⟩ := h.successor pos
  refine ⟨o, (ctou_seen ho).1, ?_⟩
  rcases safe a ctr c hc x s record.logged o ho with fsu | pcs | cfs
  · obtain ⟨_, f, steps, first, last⟩ := fsu
    exact ⟨f, steps, last, fun _ hi _ ↦ before_of_at_before hi first⟩
  · exact (never pcs.before).elim
  · obtain ⟨_, f, steps, last, first, _⟩ := cfs
    refine ⟨f, steps, last, ?_⟩
    intro i hi rot
    have no : f ⟨0, pos⟩ ∉ N.dag.atEvent i := by
      intro mem
      have before := N.dag.event_subset (N.dag.event_closed c) hi mem
      exact (Finset.mem_insert.mp before).elim (Ne.symm first.1) first.2.2
    have le := (record.ordered _ _ rot (steps.present ⟨0, pos⟩)).resolve_right no
    exact (Finset.mem_insert.mp le).resolve_left fun eq ↦
      no (Finset.mem_insert.mpr (.inl eq.symm))

variable [DecidableEq U]

theorem Advanced.expired (h : Advanced N.dag qs k c s) (safe : BeePred N.dag k qs)
    (hc : Query.challenge a ctr c ∈ qs) (record : ArchiveRecord N all qs x s)
    (sub : N.dag.atEvent c ⊆ all) (issued : idx ∈ N.issued (N.dag.atEvent c) x) :
    ¬ Retained N s x k (entry N idx) := by
  intro held
  cases eq : entry N idx with
  | none =>
    rw [eq] at held
    obtain ⟨_, small, early⟩ := held.small record.initBefore record.subset
    have pos := (Nat.zero_le _).trans_lt small
    obtain ⟨o, ho, f, steps, last, _⟩ := h.chain safe hc record pos
    exact small.not_ge (steps.many_issued record.closed record.history ho pos last early)
  | some i =>
    have same := entry_some eq
    subst idx
    obtain ⟨hi, add | rot⟩ := issued_succ_iff.mp issued
    · cases msg : N.msg i <;> simp [msg, Message.Adds, entry, Network.isUpdate] at add eq
    rw [eq] at held
    rcases held with ⟨absurd, _⟩ | ⟨j, kept, same⟩
    · contradiction
    obtain rfl := entry_some same
    have active := (issued_succ_iff.mp (issued_of_kept kept)).1
    have present := (record.records i (sub hi) x).mpr rot
    have earlier := mem_rotations.mpr ⟨active, present⟩
    have small := (mem_newest earlier).mp (retained_rotation record.history earlier kept)
    have pos := (Nat.zero_le _).trans_lt small
    obtain ⟨o, ho, f, steps, last, before⟩ := h.chain safe hc record pos
    exact small.not_ge (steps.many_after record.closed ho pos last (before _ hi present))

end Proofs.BeeKEM.Security.Live.Archive
