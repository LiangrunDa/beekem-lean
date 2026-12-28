module

public import Proofs.BeeKEM.Security.Predicate
public import Proofs.BeeKEM.Wallet

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} {N : Network U P} {qs : List (Query U)}
  {s : View} {x : U} {i j κ c : Nat}

def RecordsRotations (N : Network U P) (qs : List (Query U)) (s : View) : Prop :=
  ∀ i ∈ s, ∀ x, Query.update x i ∈ qs ↔ (N.msg i).Rotates x

def FreshRotation (N : Network U P) (x : U) (i : Nat) : Prop :=
  ∀ p, (N.msg i).fresh = some (x, p) →
    (x = N.creator → p ≠ N.initial) ∧ ∀ j, (N.msg j).fresh = some (x, p) → i = j

variable [DecidableEq U]

theorem rotation_issued (h : RecordsRotations N qs s) (hi : i ∈ rotations qs s x) :
    i+1 ∈ N.issued s x := by
  obtain ⟨his, hiu⟩ := mem_rotations.mp hi
  have hr := (h i his x).mp hiu
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ his), ?_⟩
  cases he : N.msg i <;> simp_all [Network.personal, Message.fresh, Message.Rotates]

theorem retained_rotation (h : RecordsRotations N qs s) (hi : i ∈ rotations qs s x)
    (kept : i+1 ∈ (Retention.last κ).keep (N.issued s x)) :
    i ∈ ((rotations qs s x).sort (· ≥ ·)).take κ := by
  have sub : ((rotations qs s x).filter (i < ·)).image Nat.succ ⊆
      (N.issued s x).filter (i+1 < ·) := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hl', hlt⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨rotation_issued h hl', Nat.succ_lt_succ hlt⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Nat.succ_injective] at le
  exact (mem_newest hi).mpr (le.trans_lt ((mem_newest (rotation_issued h hi)).mp kept))

theorem BeePred.retained_successor {a : U} {ctr : Nat} (safe : BeePred N.dag κ qs)
    (closed : N.dag.Closed s) (ordered : OrderedRotations N.dag qs x)
    (hc : Query.challenge a ctr c ∈ qs) (hx : Query.compromise x s ∈ qs)
    (history : RecordsRotations N qs s) (hi : i ∈ rotations qs s x)
    (kept : i+1 ∈ (Retention.last κ).keep (N.issued s x)) (incl : i ∈ N.dag.atEvent c) :
    ∃ j, Query.update x j ∈ qs ∧ i ∈ N.dag.past j ∧ j ∈ N.dag.atEvent c :=
  safe.rotation_separation closed ordered hc hx (retained_rotation history hi kept) incl

theorem BeePred.retained_leaf_separation {K : Keys P} {ops : Nat → Action U P}
    {p : P.PK} {a : U} {ctr : Nat} (safe : BeePred N.dag κ qs)
    (closed : N.dag.Closed s) (ordered : OrderedRotations N.dag qs x)
    (hc : Query.challenge a ctr c ∈ qs) (hx : Query.compromise x s ∈ qs)
    (history : RecordsRotations N qs s) (target : RecordsRotations N qs (N.dag.atEvent c))
    (honest : N.Honest K ops (N.dag.atEvent c)) (hi : i ∈ rotations qs s x)
    (key : (N.msg i).fresh = some (x, p)) (fresh : FreshRotation N x i)
    (kept : i+1 ∈ (Retention.last κ).keep (N.issued s x)) :
    (N.materialize (N.dag.atEvent c)).key x ≠ some p := by
  intro hp
  specialize fresh p key
  have source {n : Nat} (hb : N.Bound (N.dag.atEvent c) x n) : i ∈ N.dag.atEvent c ∧ n ≤ i+1 := by
    rcases Network.key_origin (N.dag.event_closed c) honest hb hp with
      ⟨_, hx', he⟩ | ⟨j, hj, hle, hk⟩
    · exact (fresh.1 hx' he).elim
    · have eq := fresh.2 j hk
      exact eq.symm ▸ And.intro hj hle
  have incl := (source (n := 0) (.inl rfl)).1
  obtain ⟨j, hu, lt, hj⟩ := safe.retained_successor closed ordered hc hx history hi kept incl
  have hrot := (target j hj x).mp hu
  have hle := (source (n := j+1) (.inr ⟨j, hj, rfl, hrot⟩)).2
  exact (Nat.not_le_of_lt (N.dag.ranked lt)) (Nat.le_of_succ_le_succ hle)

end Proofs.BeeKEM.Security
