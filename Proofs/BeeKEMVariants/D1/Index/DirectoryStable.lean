module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryIndex

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Index

open Tree

variable {s : Index} {q k : Bits} {id : Nat} {t : Tree} {o : Reply}

theorem Added.record (add : Added s q t) (h : Valid s) (good : Good 0 t)
    (k : Bits) (id : Nat) :
    (Index.mk (some t) (s.used+1)).lookup k = some id ↔
      (k = q ∧ id = s.used) ∨ s.lookup k = some id :=
  (find_iff good _ _).trans (add.occurs h _ _)

theorem Added.valid (add : Added s q t) (h : Valid s) (good : Good 0 t) :
    Valid ⟨some t,s.used+1⟩ := by
  have eq := add.record h good
  constructor
  · intro u root
    exact (Option.some.inj root : t = u) ▸ good
  · exact add.space.1.trans (congrArg (·+1) h.count)
  · intro k id hit
    rcases (eq _ _).mp hit with ⟨_, rfl⟩ | old
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.bound old)
  · intro k m id a b
    rcases (eq _ _).mp a with ⟨rfl,rfl⟩ | a
    · rcases (eq _ _).mp b with ⟨rfl,_⟩ | b
      · rfl
      exact False.elim ((Nat.lt_irrefl _) (h.bound b))
    rcases (eq _ _).mp b with ⟨_,rfl⟩ | b
    · exact False.elim ((Nat.lt_irrefl _) (h.bound a))
    exact h.unique a b
  · intro id lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | rfl
    · obtain ⟨k,m⟩ := h.all _ prev
      exact ⟨k,(eq _ _).mpr (.inr m)⟩
    exact ⟨q,(eq _ _).mpr (.inl ⟨rfl,rfl⟩)⟩

structure Stable (s : Index) (q : Bits) (o : Reply) : Prop where
  valid : Valid o.state
  found : o.state.lookup q = some o.slot
  keep : ∀ k, k ≠ q → o.state.lookup k = s.lookup k
  fresh : o.fresh = true ↔ s.lookup q = none
  next : o.fresh = true → o.slot = s.used
  reused : o.fresh = false → o.state = s ∧ s.lookup q = some o.slot
  slots : o.state.used = s.used + (if o.fresh then 1 else 0)
  space : o.state.bits = s.bits + (if o.fresh then q.size else 0)
  cost : o.frames ≤ 6*q.size + 8

theorem Effect.stable (eff : Effect s q o) (h : Valid s) : Stable s q o := by
  cases eff with
  | hit found cost =>
    unfold span at cost
    exact ⟨h,found,fun _ _ ↦ rfl,by simp [found],fun e ↦ by contradiction,
      fun _ ↦ ⟨rfl,found⟩,rfl,rfl,by dsimp only; omega⟩
  | miss absent add good cost =>
    have eq := add.record h good
    refine ⟨add.valid h good, (eq _ _).mpr (.inl ⟨rfl,rfl⟩), ?_, iff_of_true rfl absent,
      fun _ ↦ rfl,fun e ↦ by contradiction,rfl,add.space.2,?_⟩
    · intro k diff
      apply Option.ext
      intro i
      exact (eq _ _).trans (or_iff_right (fun m ↦ diff m.1))
    · unfold span at cost
      dsimp only
      omega

theorem stable (h : Valid s) (q : Bits) : Stable s q (s.intern q) := (effect h q).stable h

theorem Stable.old (ok : Stable s q o) (prev : s.lookup k = some id) :
    o.state.lookup k = some id := by
  by_cases same : k = q
  · subst k
    have no : o.fresh = false := Bool.eq_false_iff.mpr (fun yes ↦ by
      have miss := ok.fresh.mp yes
      rw [prev] at miss
      contradiction)
    rw [(ok.reused no).1, prev]
  rw [ok.keep k same,prev]

theorem Stable.bound (ok : Stable s q o) : o.slot < o.state.used := ok.valid.bound ok.found

theorem Stable.grows (ok : Stable s q o) :
    s.used ≤ o.state.used ∧ o.state.used ≤ s.used + 1 ∧ o.state.bits ≤ s.bits + q.size := by
  rw [ok.slots,ok.space]
  split <;> omega

theorem Stable.same (ok : Stable s q o) (prev : s.lookup q = some id) :
    o.state = s ∧ o.slot = id := by
  have no : o.fresh = false := Bool.eq_false_iff.mpr (fun yes ↦ by
    have miss := ok.fresh.mp yes
    rw [prev] at miss
    contradiction)
  exact ⟨(ok.reused no).1,Option.some.inj ((ok.reused no).2.symm.trans prev)⟩

theorem Stable.bounded (ok : Stable s q o) {w : Nat} (cap : q.size ≤ w) :
    o.frames ≤ 6*w + 8 := ok.cost.trans (by omega)

end BeeKEMVariants.Dynamic.Directory.Index
