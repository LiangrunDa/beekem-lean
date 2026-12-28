module

public import Proofs.BeeKEM.Security.LiveGrowingStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} [DecidableEq U] {g : Public.Group U P} {a x : U}
    {xs ys : List U}

def posted (g : Public.Group U P) (a : U) (msg : Message U P) (ys : List U) :=
  spread (g.publish a msg) g.rank (Finset.mem_insert_self _ _) ys

structure Leader (a : U) (xs : List U) (g : Public.Group U P) : Prop where
  distinct : (a :: xs).Nodup
  count : g.count a = g.rank
  others : ∀ u, u ≠ a → g.count u = 0
  size : occupied (g.net.materialize g.seen) = xs.length + 1
  members : ∀ u, (g.net.materialize g.seen).Member u ↔ u ∈ a :: xs
  absent : ∀ u, u ∉ a :: xs → ∀ j ∈ g.seen,
    (g.net.materialize (g.net.dag.atEvent j)).key u = none
  sync : ∀ u ∈ a :: xs, g.inbox u = g.seen

namespace posted

variable (g : Public.Group U P) (a : U) (msg : Message U P) (ys : List U)

theorem net : (posted g a msg ys).net = (g.publish a msg).net := spread.net _ _

theorem seen : (posted g a msg ys).seen = insert g.rank g.seen := spread.seen _ _

theorem count (x : U) : (posted g a msg ys).count x = (g.publish a msg).count x :=
  spread.count _ _ _

theorem inbox (x : U) : (posted g a msg ys).inbox x =
    let d := g.publish a msg
    if x ∈ ys then d.inbox x ∪ d.net.dag.atEvent g.rank else d.inbox x :=
  spread.inbox _ _ _

theorem rank : (posted g a msg ys).rank = g.rank + 1 :=
  (spread.rank (g := g.publish a msg) (e := g.rank) (Finset.mem_insert_self _ _) ys).trans
    (nextId_insert _)

theorem unchanged {e : Nat} (mem : e ∈ g.seen) :
    let y := posted g a msg ys
    y.net.dag.past e = g.net.dag.past e ∧
    y.net.materialize (y.net.dag.past e) = g.net.materialize (g.net.dag.past e) := by
  have stable := g.unchanged a msg
  have before : (posted g a msg ys).net = g.network a msg := net _ _ _ _
  dsimp only
  rw [before, stable.past _ mem, (stable.restrict (g.closed e mem)).materialize]
  exact ⟨rfl, rfl⟩

theorem source :
    let y := posted g a msg ys
    y.net.materialize (y.net.dag.past g.rank) = g.tree a := by
  have after : (posted g a msg ys).net = g.network a msg := net _ _ _ _
  have past : (g.network a msg).dag.past g.rank = g.inbox a := parents_new _ _ _
  dsimp only
  rw [after, past, ((g.unchanged a msg).restrict (g.sub a)).materialize]
  rfl

end posted

namespace Leader

theorem create (a : U) (p : P.PK) : Leader a [] (Public.Group.create a p) := by
  have start := Joined.create (P := P) a p
  refine ⟨by simp, ?_, ?_, start.size, start.members, start.absent, start.sync⟩
  · exact start.count
  · intro x ne
    simp [Public.Group.count, Public.Group.sent, Public.Group.base, Public.Group.create, ne, Ne.symm ne]

variable (h : Leader a xs g)
include h

theorem leader_view : g.tree a = g.net.materialize g.seen := by
  rw [Public.Group.tree, h.sync _ List.mem_cons_self]

theorem member : (g.tree a).Member a := by
  rw [h.leader_view]
  exact (h.members _).mpr List.mem_cons_self

theorem missing (out : x ∉ a :: xs) : (g.net.materialize g.seen).key x = none := by
  by_contra ne
  exact out ((h.members x).mp (Option.ne_none_iff_exists'.mp ne))

theorem height : (g.tree a).depth = Nat.clog 2 (xs.length + 2) := by
  rw [h.leader_view, (materialize_fits _ _).height, h.size]

variable (msg : Message U P)

theorem past : (g.publish a msg).net.dag.past g.rank = g.seen :=
  (parents_new _ _ _).trans (h.sync _ List.mem_cons_self)

theorem post_view :
    let d := g.publish a msg
    d.net.materialize d.seen = msg.apply (g.net.materialize g.seen) := by
  let d := g.publish a msg
  have all : d.net.dag.atEvent g.rank = d.seen := congrArg (insert g.rank) (h.past msg)
  have old : d.net.materialize g.seen = g.net.materialize g.seen :=
    (g.unchanged a msg).materialize
  have now : d.net.msg g.rank = msg := ite_eq_left rfl
  change d.net.materialize d.seen = _
  rw [← all, Network.at_event, now, h.past msg, old]

theorem invite (out : x ∉ a :: xs) {pk : P.PK} (add : msg = .add x pk) :
    (g.publish a msg).invited x g.rank = true := by
  have now : (g.publish a msg).net.msg g.rank = msg := ite_eq_left rfl
  rw [Public.Group.invited, now, add]
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true rfl, decide_eq_true ?_⟩
  intro j hj member
  rw [h.past] at hj
  rw [Joined.old_view pk hj, h.absent x out j hj] at member
  contradiction

theorem ready (good : (a :: ys).Nodup) (hx : x ∈ ys)
    (haveKey : (msg.apply (g.net.materialize g.seen)).Member x)
    (prior : x ∈ xs ∨ x ∉ a :: xs ∧ ∃ pk, msg = .add x pk) :
    (g.publish a msg).ready x g.rank = true := by
  let d := g.publish a msg
  have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (eq ▸ hx)
  have unchanged : d.inbox x = g.inbox x := ite_eq_right ne
  have fresh : g.rank ∉ d.inbox x := by
    rw [unchanged]
    exact fun mem ↦ (nextId_fresh _) (g.sub _ mem)
  have full : d.net.dag.atEvent g.rank = d.seen := congrArg (insert g.rank) (h.past msg)
  have merged : d.merge x g.rank x = d.seen := by
    rw [Public.Group.merge, ite_eq_left rfl, full, Finset.union_eq_right.mpr (d.sub _)]
  have mem : (d.net.materialize d.seen).Member x := by rw [h.post_view]; exact haveKey
  change d.ready _ _ = _
  rw [Public.Group.ready, merged, Option.isSome_iff_exists.mpr mem, decide_eq_true fresh]
  rw [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨rfl, ?_⟩
  rcases prior with before | ⟨out, pk, add⟩
  · apply Or.inl
    apply decide_eq_true
    rw [unchanged, h.sync x (List.mem_cons_of_mem _ before), h.past]
  · exact .inr (h.invite msg out add)

theorem closed (good : (a :: ys).Nodup) (sub : xs ⊆ ys)
    (size : occupied (msg.apply (g.net.materialize g.seen)) = ys.length + 1)
    (active : ∀ u, (msg.apply (g.net.materialize g.seen)).Member u ↔ u ∈ a :: ys) :
    Leader a ys (posted g a msg ys) := by
  let d := g.publish a msg
  have full : d.net.dag.atEvent g.rank = d.seen := congrArg (insert g.rank) (h.past msg)
  have post : d.net.materialize d.seen = _ := h.post_view msg
  have state : (posted g a msg ys).seen = d.seen := posted.seen _ _ _ _
  have net : (posted g a msg ys).net = d.net := posted.net _ _ _ _
  refine ⟨good, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posted.rank, posted.count, Public.Group.count_new, h.count]
  · intro x ne
    rw [posted.count, other_count ne, h.others x ne]
  · rw [net, state, post, size]
  · rw [net, state, post]
    exact active
  · intro u absent j hj
    rw [net]
    rw [state] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [full]
      by_contra bad
      exact absent ((active u).mp (post ▸ Option.ne_none_iff_exists'.mp bad))
    · have sub' : a :: xs ⊆ a :: ys := List.cons_subset_cons _ sub
      have stable := g.unchanged a msg
      have eq : d.net.dag.atEvent j = g.net.dag.atEvent j :=
        congrArg (insert j) (stable.past _ hj)
      rw [eq]
      exact ((stable.restrict (g.net.dag.event_subset g.closed hj)).materialize ▸
        h.absent _ (fun hu ↦ absent (sub' hu)) _ hj)
  · intro u hu
    rw [state, posted.inbox]
    rcases List.mem_cons.mp hu with rfl | mem
    · rw [ite_eq_right (List.nodup_cons.mp good).1]
      change g.advance u u = insert g.rank g.seen
      rw [Public.Group.advance, ite_eq_left rfl, h.sync _ List.mem_cons_self]
    · rw [ite_eq_left mem, full, Finset.union_eq_right.mpr (d.sub _)]

theorem inviteStep (pk : P.PK) (out : x ∉ a :: xs) :
    Leader a (x :: xs) (posted g a (.add x pk) (x :: xs)) ∧
      ∀ y ∈ x :: xs, (g.publish a (.add x pk)).ready y g.rank = true := by
  have good : (a :: x :: xs).Nodup := by
    have ha := (List.nodup_cons.mp h.distinct).1
    have rest := (List.nodup_cons.mp h.distinct).2
    simp only [List.nodup_cons, List.mem_cons, not_or] at out ⊢
    exact ⟨⟨Ne.symm out.1, ha⟩, out.2, rest⟩
  have new (y : U) : ((Message.add x pk).apply (g.net.materialize g.seen)).Member y ↔
      y ∈ a :: x :: xs := by
    rw [Message.apply, Tree.Member, Tree.key_add _ _ _ _ (h.missing out)]
    by_cases eq : y = x
    · simp [eq]
    · rw [ite_eq_right eq, ← Tree.Member, h.members]
      simp [eq]
  refine ⟨h.closed _ good (List.subset_cons_of_subset _ (List.Subset.refl xs)) ?_ new, ?_⟩
  · rw [Message.apply, occupied_add, h.size, List.length_cons]
  · intro y hy
    apply h.ready _ good hy ((new y).mpr (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr ⟨out, pk, rfl⟩
    · exact .inl hy

theorem rotateStep (I : Public.Inputs U P) :
    Leader a xs (posted g a (Round.message I g a) xs) ∧
      ∀ y ∈ xs, (Round.post I g a).ready y g.rank = true := by
  have mem (y : U) : ((Round.message I g a).apply (g.net.materialize g.seen)).Member y ↔
      y ∈ a :: xs := by
    rw [← h.members, Round.message, Message.apply]
    simp only [Tree.Member, Tree.key_install, ← Option.ne_none_iff_exists']
    split
    · rename_i h
      rw [h.1]
      exact iff_of_true (by simp) h.2
    · rfl
  refine ⟨h.closed _ h.distinct (List.Subset.refl _) ?_ mem, ?_⟩
  · rw [Round.message, Message.apply, occupied_install, h.size]
  · exact fun y hy ↦ h.ready _ h.distinct hy ((mem y).mpr (List.mem_cons_of_mem _ hy)) (.inl hy)

end Leader

end Proofs.BeeKEM.Security.Live.Growing
