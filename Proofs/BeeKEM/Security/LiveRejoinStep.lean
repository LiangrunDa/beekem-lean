module

public import Proofs.BeeKEM.Security.LiveIntervalTwoFamily
public import Proofs.BeeKEM.Security.LiveWaveReturnStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave
open Live.Wave.Return (removed restored present back removed_key restored_key excluded)

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a x : U} {g : Public.Group U P} {xs : List U} {p : Nat}
    (I : Public.Inputs U P) (k : Nat)

structure Duo (a x : U) (g : Public.Group U P) : Prop where
  ne : x ≠ a
  mine : g.inbox a = g.seen
  other : g.inbox x = g.seen
  creator : (g.net.materialize g.seen).Member a
  peer : (g.net.materialize g.seen).Member x
  count : g.count a = g.rank
  zero : g.count x = 0

theorem prepared (s : Prepared a x xs p g) : Duo a x g := by
  have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp s.distinct).1 (by simp [eq])
  have mem : x ∈ a :: x :: xs := List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨ne, s.sync a List.mem_cons_self, s.sync x mem, (s.members a).mpr List.mem_cons_self,
    (s.members x).mpr mem, s.count, s.others x ne⟩

namespace Duo

variable (h : Duo a x g)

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

theorem remove_step :
    I.plain k (some g, ∅) (.remove a x) =
      ⟨(some (removed a x g), ∅),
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
    I.plain k (some d, ∅) (.add a x) =
      ⟨(some b, ∅), .inl (.published (d.count a + 1) (b.entry d.rank)),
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
    I.plain k (some b, ∅) (.deliver a (g.rank + 2) x) =
      ⟨(some d, ∅), .inl (.delivered (removed a x g).rank),
        (removed a x g).rank, d.inbox x, false⟩ := by
  have count : (removed a x g).count a + 1 = g.rank + 2 := by
    rw [removed, Public.Group.count_new, h.count]
  have hit : (restored I a x g).index a (g.rank + 2) = some (removed a x g).rank := by
    rw [← count]
    exact (removed a x g).index_new a _
  simp only [Public.Inputs.plain, Public.Inputs.process, Public.Group.deliver, hit,
    dite_eq_left (present I a x g), ite_eq_left (ready I h)]
  rfl

theorem again : Duo a x (back I a x g) := by
  let d := removed a x g
  let b := restored I a x g
  let z := back I a x g
  have left : z.inbox a = b.inbox a := ite_eq_right h.ne.symm
  have full : b.inbox a = b.seen := h.complete I
  have active : (b.tree a).key a = (g.tree a).key a := by
    have gone : (d.tree a).key x = none := by
      rw [show d = _ from rfl, removed_key, ite_eq_left rfl]
    change ((d.publish a (.add x (I.initial x))).tree a).key a = _
    rw [Public.Group.own_new, Message.apply, Tree.key_add _ _ _ _ gone, ite_eq_right h.ne.symm]
    exact (removed_key _ _ _ _).trans (ite_eq_right h.ne.symm)
  have eq : b.net.materialize b.seen = b.tree a := by rw [Public.Group.tree, full]
  refine ⟨h.ne, left.trans full, h.merged I, ?_, ?_, ?_, ?_⟩
  · change (b.net.materialize b.seen).Member a
    rw [eq, Tree.Member, active, h.current]
    exact h.creator
  · change (b.net.materialize b.seen).Member x
    rw [eq]
    exact ⟨_, restored_key I a x g⟩
  · change b.count a = b.rank
    have old : d.count a = d.rank :=
      ((g.count_new a _).trans (congrArg Nat.succ h.count)).trans (nextId_insert _).symm
    exact ((d.count_new a _).trans (congrArg Nat.succ old)).trans (nextId_insert _).symm
  · exact (other_count (g := d) h.ne _).trans ((other_count (g := g) h.ne _).trans h.zero)

end Duo

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
