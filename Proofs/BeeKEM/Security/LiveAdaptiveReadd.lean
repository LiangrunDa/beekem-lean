module

public import Proofs.BeeKEM.Security.LiveAdaptiveSubset

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wave.Return (back removed restored excluded restored_key removed_key present)

variable [DecidableEq U] {a x : U} {g : Public.Group U P}
    (I : Public.Inputs U P) (k : Nat)

structure Pair (a x : U) (g : Public.Group U P) : Prop where
  ne : x ≠ a
  mine : g.inbox a = g.seen
  other : g.inbox x = g.seen
  creator : (g.net.materialize g.seen).Member a
  peer : (g.net.materialize g.seen).Member x

namespace Pair

variable (h : Pair a x g)

include h

theorem current : g.tree a = g.net.materialize g.seen := by rw [Public.Group.tree, h.mine]

theorem synced : (removed a x g).inbox a = (removed a x g).seen :=
  g.own_all a _ h.mine

theorem complete : (restored I a x g).inbox a = (restored I a x g).seen :=
  (removed a x g).own_all a _ (synced h)

theorem original : (restored I a x g).net.dag.past (removed a x g).rank =
    (removed a x g).seen :=
  (show (restored I a x g).net.dag.past (removed a x g).rank = (removed a x g).inbox a from
    parents_new _ _ _).trans (synced h)

theorem merged : (restored I a x g).merge x (removed a x g).rank x = (restored I a x g).seen := by
  let b := restored I a x g
  have all : b.net.dag.atEvent (removed a x g).rank = b.seen :=
    ((removed a x g).own_event a _).trans (complete I h)
  rw [Public.Group.merge, ite_eq_left rfl, all, Finset.union_eq_right.mpr (b.sub x)]

theorem back_key : ((back I a x g).tree x).key x = some (I.initial x) := by
  have view : (back I a x g).inbox x = (restored I a x g).inbox a :=
    (merged I h).trans (complete I h).symm
  rw [Public.Group.tree, view]
  exact restored_key _ _ _ _

theorem pending : (restored I a x g).inbox x = g.seen := by
  have a₁ : (removed a x g).inbox x = g.inbox x := ite_eq_right h.ne
  have a₂ : (restored I a x g).inbox x = (removed a x g).inbox x := ite_eq_right h.ne
  exact a₂.trans (a₁.trans (h.other))

theorem invited : (restored I a x g).invited x (removed a x g).rank = true := by
  have now : (restored I a x g).net.msg (removed a x g).rank = .add x (I.initial x) :=
    ite_eq_left rfl
  rw [Public.Group.invited, now, Bool.and_eq_true]
  refine ⟨decide_eq_true rfl, decide_eq_true ?_⟩
  intro i hi prior
  rw [original I h] at hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw [excluded I] at prior
    contradiction
  · rw [pending I h]
    exact hi

theorem ready : (restored I a x g).ready x (removed a x g).rank = true := by
  have fresh : (removed a x g).rank ∉ g.seen :=
    fun hi ↦ nextId_fresh _ (Finset.mem_insert_of_mem hi)
  have key : ((restored I a x g).net.materialize (restored I a x g).seen).key x =
      some (I.initial x) := by
    rw [← complete I h]
    exact restored_key _ _ _ _
  rw [Public.Group.ready, merged I h, pending I h, invited I h, key]
  simp [fresh]

variable (used : Finset (U × Nat))

theorem remove_step :
    I.plain k (some g, used) (.remove a x) =
      ⟨(some (removed a x g), used),
        .inl (.published (g.count a + 1) ((removed a x g).entry g.rank)),
        g.rank, (removed a x g).seen, false⟩ := by
  have own : ((g.tree a).key a).isSome = true := by
    rw [h.current]
    exact Option.isSome_iff_exists.mpr h.creator
  have peer : ((g.tree a).key x).isSome = true := by
    rw [h.current]
    exact Option.isSome_iff_exists.mpr h.peer
  simp only [Public.Inputs.plain, Public.Inputs.process, own, peer,
    decide_eq_true h.ne.symm, Bool.and_self, ↓reduceIte]
  rfl

theorem add_step :
    let d := removed a x g
    let b := restored I a x g
    I.plain k (some d, used) (.add a x) =
      ⟨(some b, used), .inl (.published (d.count a + 1) (b.entry d.rank)),
        d.rank, b.seen, false⟩ := by
  have own : ((g.tree a).key a).isSome = true := by
    rw [h.current]
    exact Option.isSome_iff_exists.mpr h.creator
  simp only [Public.Inputs.plain, Public.Inputs.process, removed_key, ite_eq_right h.ne.symm,
    own, Option.isNone_none, Bool.and_self, ↓reduceIte]
  rfl

theorem receive_step :
    let b := restored I a x g
    let d := back I a x g
    I.plain k (some b, used) (.deliver a ((removed a x g).count a + 1) x) =
      ⟨(some d, used), .inl (.delivered (removed a x g).rank),
        (removed a x g).rank, d.inbox x, false⟩ := by
  have hit : (restored I a x g).index a ((removed a x g).count a + 1) =
      some (removed a x g).rank := (removed a x g).index_new a _
  simp only [Public.Inputs.plain, Public.Inputs.process, Public.Group.deliver, hit,
    dite_eq_left (present I a x g), ite_eq_left (ready I h)]
  rfl

end Pair

variable {b : U} (h : Pair a b g)
include h

theorem cycle_change : Rejoin.Change b (I.initial b) g.rank (back I a b g) := by
  let d := removed a b g
  let z := restored I a b g
  have middle : d.rank = g.rank+1 := nextId_insert _
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_, excluded I, ?_⟩
  · rw [← middle]; exact Finset.mem_insert_self _ _
  · change g.rank ∈ z.net.dag.past (g.rank+1)
    rw [← middle, show z.net.dag.past d.rank = d.seen from h.original I]
    exact Finset.mem_insert_self _ _
  · change (z.net.materialize (z.net.dag.atEvent (g.rank + 1))).key b = _
    rw [← middle, show z.net.dag.atEvent d.rank = z.inbox a from d.own_event a _]
    exact restored_key I a b g

theorem active :
    let d := back I a b g
    Rejoin.Active d.seen [b] d := by
  let d := back I a b g
  have full : d.inbox b = d.seen := h.merged I
  refine ⟨Finset.Subset.refl _, fun _ mem out ↦ (out mem).elim, ?_, ?_⟩
  · intro x hit
    obtain rfl := List.mem_singleton.mp hit
    rw [← show (back I a x g).inbox x = _ from full]
    exact ⟨_, h.back_key I⟩
  · intro x hit
    obtain rfl := List.mem_singleton.mp hit
    exact full.symm.subset

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd
