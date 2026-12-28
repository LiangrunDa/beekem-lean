module

public import Proofs.BeeKEM.Security.GeneralWideEarly

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {all : View} {u a : U} {τ σ : Tape P}
  {c r i j d : Nat}

theorem Ancestor.row_leaf
    (path : Ancestor N ops all (pathSlot a i (N.materialize (N.dag.past i)).depth j)
      (.layer c 0))
    (hi : i ∈ all) (row : ops i = .update a σ)
    (le : j ≤ (N.materialize (N.dag.past i)).depth) :
    Ancestor N ops all (.person a (i+1)) (.layer c 0) := by
  induction j with
  | zero => exact path
  | succ j ih =>
    exact ih (Relation.ReflTransGen.head ⟨i, hi, a, σ, row, j, le, rfl, .inl rfl⟩ path)
      (Nat.le_of_succ_le le)

namespace Live.Archive

theorem RecentInputs.row (recent : RecentInputs N ops all c a r)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hc : c ∈ all) (target : ops c = .update u τ)
    (hi : i ∈ all) (row : ops i = .update a σ)
    (le : j ≤ (N.materialize (N.dag.past i)).depth)
    (path : Ancestor N ops all (pathSlot a i (N.materialize (N.dag.past i)).depth j)
      (.layer c 0)) :
    i ∈ N.dag.atEvent c ∧ r < i := by
  have leaf := Ancestor.row_leaf path hi row le
  obtain ⟨e, mem, lt, _, eq⟩ := recent.after closed honest hc target leaf
  obtain rfl := Nat.succ.inj (entry_some eq)
  exact ⟨mem, lt⟩

theorem recent_layer (recent : ∀ x, RecentInputs N ops all c x r)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hc : c ∈ all) (target : ops c = .update u τ)
    (path : Ancestor N ops all (.layer i d) (.layer c 0)) :
    i ∈ N.dag.atEvent c ∧ r < i := by
  obtain ⟨mem, b, ρ, row, _, lt, _, lower, _⟩ := path.expand closed honest hc target
  exact (recent b).row closed honest hc target (N.dag.event_subset closed hc mem) row lt.le lower

theorem recent_spare (recent : ∀ x, RecentInputs N ops all c x r)
    (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (hc : c ∈ all) (target : ops c = .update u τ)
    (path : Ancestor N ops all (.spare i d) (.layer c 0)) :
    i ∈ N.dag.atEvent c ∧ r < i := by
  rcases path.cases_head with eq | ⟨_, edge, rest⟩
  · contradiction
  obtain ⟨e, he, b, ρ, row, j, lt, rfl, input⟩ := edge
  rcases input with eq | ⟨_, _, src, _⟩
  · cases j <;> simp [pathSlot] at eq
  · rw [src.1]
    exact (recent b).row closed honest hc target he row lt rest

end Live.Archive

namespace Live.Wide.Origin

variable {m q h : Nat} {y : BeeKEM.Sample (User m) P} {hh : 0 < h}
  {b : User m} {dst : Address m q h}

def InSegment (r c : Nat) : Address m q h → Prop
  | .inl _ => False
  | .inr (.inl (i, _)) | .inr (.inr (i, _)) => r ≤ i.val ∧ i.val < c

theorem Bounded.in_segment (bound : Bounded q y) (hc : c ∈ y.seen)
    (mem : i ∈ y.net.dag.atEvent c) (late : r < i) :
    r ≤ (Repeated.slot q i).val ∧ (Repeated.slot q i).val < c := by
  have eq := bound.number (y.net.dag.event_subset y.closed hc mem)
  have le : i ≤ c := (Finset.mem_insert.mp mem).elim Eq.le fun past ↦
    (y.net.dag.ranked past).le
  omega

theorem Reserved.in_segment (reserved : Reserved hh y c dst) (bound : Bounded q y)
    (hc : c ∈ y.seen) (target : y.ops c = .update b τ)
    (recent : ∀ x, Archive.RecentInputs y.net y.ops y.seen c x r) :
    InSegment r c dst := by
  obtain ⟨src, path, eq⟩ := reserved
  cases src with
  | person x idx =>
    obtain ⟨i, hi, lt, _, entry⟩ := (recent x).after y.closed y.honest hc target path
    obtain rfl := Option.some.inj eq
    rw [entry]
    exact bound.in_segment hc hi lt
  | layer i d =>
    obtain ⟨hi, lt⟩ := Archive.recent_layer recent y.closed y.honest hc target path
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      exact bound.in_segment hc hi lt
    · contradiction
  | spare i d =>
    obtain ⟨hi, lt⟩ := Archive.recent_spare recent y.closed y.honest hc target path
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      exact bound.in_segment hc hi lt
    · contradiction

end Live.Wide.Origin

end Proofs.BeeKEM.Security
