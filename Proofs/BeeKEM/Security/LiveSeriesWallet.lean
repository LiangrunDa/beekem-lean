module

public import Proofs.BeeKEM.Security.LiveSeriesOpen
public import Proofs.BeeKEM.Security.Snapshot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {k idx q m : Nat} {x u : Bool} {p : P.PK}
    {initial : Bool → P.PK} {leaf : Bool → Nat → P.PK} {g : Public.Group Bool P}
    {I : Public.Inputs Bool P}

def CanShow (u : Bool) (m : Nat) (x : Bool) (j : Nat) : Prop :=
  if j ≤ 2 then x = u else if x = u then j ≠ m+1 else m+1 ≤ j

def Access (k : Nat) (u : Bool) (m : Nat) (g : Public.Group Bool P) (x : Bool) : Prop :=
  ∀ j ∈ (Retention.last k).keep (g.net.issued (g.inbox x) x), CanShow u m x j

theorem Ready.issued_ne (h : Ready initial leaf g) (x : Bool) :
    g.net.issued (g.inbox x) x ≠ ∅ := by
  apply Finset.ne_empty_iff_nonempty.mpr
  cases x
  · exact ⟨0, by simp [Network.issued, Network.personal, h.ledger.creator]⟩
  · exact ⟨1+1, issued_succ_iff.mpr ⟨h.received true,
      .inl (by rw [h.ledger.invitation]; rfl)⟩⟩

theorem Ready.retained_eq (h : Ready I.initial leaf g) (x : Bool) :
    I.retained (some g) k x = g.net.archive (g.inbox x) x (.last k) := by
  simp only [Public.Inputs.retained, ite_eq_right (h.issued_ne x)]

theorem Ready.record_source (h : Ready initial leaf g)
    (issued : idx ∈ g.net.issued (g.inbox x) x)
    (key : g.net.personal x idx = some p) :
    (idx ≤ 2 ∧ p = initial x) ∨
      ∃ j ∈ g.inbox x, 2 ≤ j ∧ idx = j+1 ∧ p = leaf x j := by
  cases idx with
  | zero =>
    rw [Network.personal, h.ledger.creator, h.ledger.firstKey] at key
    split at key
    · rename_i self
      subst x
      exact .inl ⟨by decide, (Option.some.inj key).symm⟩
    · contradiction
  | succ j =>
    have inbox := (issued_succ_iff.mp issued).1
    by_cases first : j = 1
    · subst j
      rw [Network.personal, h.ledger.invitation, Message.fresh, Option.bind_some] at key
      split at key
      · rename_i self
        change true = x at self
        subst x
        exact .inl ⟨le_rfl, (Option.some.inj key).symm⟩
      · contradiction
    obtain ⟨past, a, path, old, update, leafEq⟩ := h.ledger.updates j (g.sub x inbox) first
    rw [Network.personal, update, Message.fresh, Option.bind_some] at key
    split at key
    · rename_i self
      change a = x at self
      subst a
      exact .inr ⟨j, inbox, g.net.dag.ranked past, rfl, (Option.some.inj key).symm.trans leafEq⟩
    · contradiction

theorem Ready.available (h : Ready I.initial leaf g) (access : Access k u m g x)
    (bound : g.rank ≤ q+1) (mem : p ∈ I.retained (some g) k x) :
    Available I.initial leaf q u m x p := by
  rw [h.retained_eq x] at mem
  obtain ⟨j, kept, key⟩ := List.mem_filterMap.mp mem
  have can := access j kept
  rcases h.record_source (issued_of_kept kept) key with ⟨le, eq⟩ | ⟨i, seen, lo, rfl, eq⟩
  · rw [CanShow, ite_eq_left le] at can
    exact .inl ⟨can, eq⟩
  · have hi : i < g.rank := lt_nextId (g.sub x seen)
    refine .inr ⟨i, lo, by omega, ?_, eq⟩
    rw [CanShow, ite_eq_right (by omega : ¬ i+1 ≤ 2)] at can
    by_cases hx : x = u <;> simp [hx] at can ⊢ <;> exact can

theorem access_initial (k m : Nat) (u : Bool) (g : Public.Group Bool P) (start : g.rank ≤ 2) :
    Access k u m g u := by
  intro j kept
  have lo : j ≤ 2 := by
    cases j with
    | zero => decide
    | succ i =>
      have seen := (issued_succ_iff.mp (issued_of_kept kept)).1
      have lt : i < g.rank := lt_nextId (g.sub u seen)
      omega
  rw [CanShow, ite_eq_left lo]

end Proofs.BeeKEM.Security.Live.Series
