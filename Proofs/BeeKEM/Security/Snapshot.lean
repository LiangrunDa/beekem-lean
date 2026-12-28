module

public import Proofs.BeeKEM.Security.Separation

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} [DecidableEq U]

def HasPersonal (N : Network U P) (s : View) (x : U) (p : P.PK) : Prop :=
  ∃ n ∈ N.issued s x, N.personal x n = some p

def DistinctPersonal (N : Network U P) (s : View) : Prop :=
  ∀ x y i j p, i ∈ N.issued s x → j ∈ N.issued s y →
    N.personal x i = some p → N.personal y j = some p → x = y ∧ i = j

def Exposed (N : Network U P) (qs : List (Query U)) (κ : Nat) (p : P.PK) : Prop :=
  ∃ x s, Query.compromise x s ∈ qs ∧ p ∈ N.archive s x (.last κ)

structure Snapshots (N : Network U P) (qs : List (Query U)) (all : View) : Prop where
  subset : ∀ x s, Query.compromise x s ∈ qs → s ⊆ all
  closed : ∀ x s, Query.compromise x s ∈ qs → N.dag.Closed s
  records : RecordsRotations N qs all
  ordered : ∀ x, OrderedRotations N.dag qs x
  seenUpdate : ∀ x s, Query.compromise x s ∈ qs → ∃ i ∈ s, IsUpdate qs i
  initBefore : ∀ x i j, i ∈ all → j ∈ all → (N.msg i).Adds x → (N.msg j).Rotates x → i < j

variable {N : Network U P} {qs : List (Query U)} {all s : View}
  {κ n i c ctr : Nat} {x a : U} {p : P.PK}

theorem issued_subset (N : Network U P) (x : U) (sub : s ⊆ all) :
    N.issued s x ⊆ N.issued all x := by
  intro j hj
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr
    ⟨Finset.insert_subset_insert 0 (Finset.image_subset_image sub) hm, hp⟩

theorem issued_of_kept (kept : n ∈ (Retention.last κ).keep (N.issued s x)) :
    n ∈ N.issued s x :=
  (Finset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take kept)

theorem Exposed.hasPersonal (h : Exposed N qs κ p) (snap : Snapshots N qs all) :
    ∃ x, HasPersonal N all x p := by
  obtain ⟨u, seen, hu, hm⟩ := h
  obtain ⟨j, kept, hj⟩ := List.mem_filterMap.mp hm
  exact ⟨u, j, issued_subset N u (snap.subset u seen hu) (issued_of_kept kept), hj⟩

theorem issued_succ_iff :
    i + 1 ∈ N.issued s x ↔ i ∈ s ∧ ((N.msg i).Adds x ∨ (N.msg i).Rotates x) := by
  simp [Network.issued]
  cases h : N.msg i <;>
    simp [Network.personal, h, Message.fresh, Message.Adds, Message.Rotates] <;> grind

theorem UpdateChain.many_issued {f : Fin κ → Nat} {o : Nat}
    (chain : UpdateChain N.dag qs x f) (closed : N.dag.Closed s)
    (history : RecordsRotations N qs s) (ho : o ∈ s) (pos : 0 < κ)
    (last : f ⟨κ - 1, by omega⟩ ∈ N.dag.atEvent o)
    (early : ∀ j ∈ s, (N.msg j).Rotates x → n < j + 1) :
    κ ≤ ((N.issued s x).filter (n < ·)).card := by
  have sub : Finset.univ.image (Nat.succ ∘ f) ⊆ (N.issued s x).filter (n < ·) := by
    intro i hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    have hr := N.dag.event_subset closed ho (chain.before_end pos last r)
    have rot := (history _ hr x).mp (chain.present r)
    exact Finset.mem_filter.mpr ⟨issued_succ_iff.mpr ⟨hr, .inr rot⟩, early _ hr rot⟩
  have inj := Nat.succ_injective.comp chain.strictMono.injective
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

theorem BeePred.initial_successor (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (hc : Query.challenge a ctr c ∈ qs) (hx : Query.compromise x s ∈ qs)
    (sub : N.dag.atEvent c ⊆ all) (kept : n ∈ (Retention.last κ).keep (N.issued s x))
    (early : ∀ j ∈ all, (N.msg j).Rotates x → n < j + 1) :
    ∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ n < j + 1 := by
  obtain ⟨i, hi, hu⟩ := snap.seenUpdate x s hx
  obtain ⟨o, ho, _⟩ := ctou_covers (g := N.dag) hi hu
  have small := (mem_newest (issued_of_kept kept)).mp kept
  have noChain (pos : 0 < κ) (f : Fin κ → Nat) (chain : UpdateChain N.dag qs x f)
      (last : f ⟨κ - 1, by omega⟩ ∈ N.dag.atEvent o) : False := by
    have hs := snap.subset x s hx
    have history : RecordsRotations N qs s := fun j hj ↦ snap.records j (hs hj)
    exact small.not_ge (chain.many_issued (snap.closed x s hx) history (ctou_seen ho).1
      pos last (fun j hj ↦ early j (hs hj)))
  rcases safe a ctr c hc x s hx o ho with fsu | pcs | cfs
  · obtain ⟨pos, f, chain, _, last⟩ := fsu
    exact (noChain pos f chain last).elim
  · obtain ⟨j, hj, _, before⟩ := pcs
    have rot := (snap.records j (sub before) x).mp hj
    exact ⟨j, before, rot, early j (sub before) rot⟩
  · obtain ⟨pos, f, chain, last, _⟩ := cfs
    exact (noChain pos f chain last).elim

theorem BeePred.archive_successor (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all)
    (hc : Query.challenge a ctr c ∈ qs) (hx : Query.compromise x s ∈ qs)
    (sub : N.dag.atEvent c ⊆ all) (kept : n ∈ (Retention.last κ).keep (N.issued s x))
    (incl : n ∈ N.issued (N.dag.atEvent c) x) :
    ∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ n < j + 1 := by
  cases n with
  | zero => exact safe.initial_successor snap hc hx sub kept (fun _ _ _ ↦ Nat.zero_lt_succ _)
  | succ i =>
    obtain ⟨hi, hi'⟩ := issued_succ_iff.mp incl
    rcases hi' with add | rotate
    · exact safe.initial_successor snap hc hx sub kept fun j hj rot ↦
        Nat.succ_lt_succ (snap.initBefore x i j (sub hi) hj add rot)
    · have his := (issued_succ_iff.mp (issued_of_kept kept)).1
      have history : RecordsRotations N qs s :=
        fun j hj ↦ snap.records j (snap.subset x s hx hj)
      have hr := mem_rotations.mpr ⟨his, (history i his x).mpr rotate⟩
      obtain ⟨j, hj, later, before⟩ :=
        safe.retained_successor (snap.closed x s hx) (snap.ordered x) hc hx history hr kept hi
      exact ⟨j, before, (snap.records _ (sub before) x).mp hj,
        Nat.succ_lt_succ (N.dag.ranked later)⟩

theorem BeePred.archive_separation {K : Keys P} {ops : Nat → Action U P}
    (safe : BeePred N.dag κ qs) (snap : Snapshots N qs all) (fresh : DistinctPersonal N all)
    (hc : Query.challenge a ctr c ∈ qs) (sub : N.dag.atEvent c ⊆ all)
    (honest : N.Honest K ops (N.dag.atEvent c)) (ex : Exposed N qs κ p) (y : U) :
    (N.materialize (N.dag.atEvent c)).key y ≠ some p := by
  intro hp
  obtain ⟨u, seen, hu, hm⟩ := ex
  obtain ⟨n, kept, hk⟩ := List.mem_filterMap.mp hm
  have hn := issued_subset N u (snap.subset u seen hu) (issued_of_kept kept)
  have source {b} (bound : N.Bound (N.dag.atEvent c) y b) :
      u = y ∧ n ∈ N.issued (N.dag.atEvent c) u ∧ b ≤ n := by
    have origin := Network.key_origin (N.dag.event_closed c) honest bound hp
    obtain ⟨j, hj, le, he⟩ := Network.issued_origin origin (Finset.Subset.refl _)
    obtain ⟨eq, eq'⟩ := fresh u y n j p hn (issued_subset N y sub hj) hk he
    exact ⟨eq, eq.symm ▸ eq'.symm ▸ hj, eq'.symm ▸ le⟩
  obtain ⟨rfl, incl, _⟩ := source (b := 0) (.inl rfl)
  obtain ⟨j, hj, hr, lt⟩ := safe.archive_successor snap hc hu sub kept incl
  exact lt.not_ge (source (b := j + 1) (.inr ⟨j, hj, rfl, hr⟩)).2.2

end Proofs.BeeKEM.Security
