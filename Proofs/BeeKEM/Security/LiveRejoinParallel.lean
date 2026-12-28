module

public import Proofs.BeeKEM.Security.LiveRejoinActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave

variable {U : Type} {P : Suite}

variable [DecidableEq U] {a b : U} {g : Public.Group U P} {xs : List U} {e : Nat} {v : View}

theorem Duo.distinct (h : Duo a b g) : [a,b].Nodup := by simp [h.ne.symm]

structure Pending (a b : U) (xs : List U) (v : View) (e : Nat) (g : Public.Group U P) : Prop
    extends Parallel (a :: b :: xs) v e g where
  distinct : (a :: b :: xs).Nodup
  findA : g.index a (e+1) = some e
  findB : g.index b 1 = some (e+1)
  mineA : e ∈ g.inbox a
  mineB : e+1 ∈ g.inbox b
  freshA : ∀ x ∈ b :: xs, e ∉ g.inbox x
  freshB : ∀ x ∈ a :: xs, e+1 ∉ g.inbox x

variable (I : Public.Inputs U P) (k : Nat)

theorem Duo.fork (h : Duo a b g) (rank : g.rank = e) :
    ∃ d, Run I k (some g, ∅) (pair a b e)
      (some d, used a b e) (pairLog a b e) ∧
      Pending a b [] g.seen e d := by
  rw [← rank]
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  let p := Round.post I g a
  let d := Round.post I p b
  have hp : Active g.seen ([a,b]) p := h.active.post I List.mem_cons_self
  have hd : Active g.seen ([a,b]) d :=
    hp.post I (List.mem_cons_of_mem _ List.mem_cons_self)
  have id : p.rank = g.rank+1 := nextId_insert _
  have before : p.inbox b = g.seen :=
    (show p.inbox b = g.inbox b from ite_eq_right nb).trans
      h.other
  have count : p.count b = 0 := (other_count nb (Round.message I g a)).trans h.zero
  have index : p.index a (g.rank+1) = some g.rank := by
    simpa only [h.count, p, Round.post] using g.index_new a (Round.message I g a)
  have pa : p.net.dag.past g.rank = g.seen := (show p.net.dag.past g.rank = g.inbox a from parents_new _ _ _).trans h.mine
  have pb : d.net.dag.past p.rank = p.inbox b := parents_new _ _ _
  have op : g.rank ∈ p.seen := Finset.mem_insert_self _ _
  have early : g.rank ∉ g.seen := nextId_fresh _
  have later : p.rank ∉ p.seen := nextId_fresh _
  have fresh : g.rank+1 ∉ g.seen := by
    rw [← id]
    exact fun hm ↦ later (Finset.mem_insert_of_mem hm)
  have ha := query I k ∅ (h.active.member List.mem_cons_self) (congrArg Nat.succ h.count) (Finset.notMem_empty _)
  have hb := query I k {(a, g.rank+1)} (hp.member (List.mem_cons_of_mem _ List.mem_cons_self))
    (congrArg Nat.succ count) (by simp [nb])
  rw [id] at hb
  refine ⟨d, ha.append hb, ⟨hd, early, fresh,
    ?_, ?_, ?_, ?_⟩, h.distinct, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((p.unchanged b (Round.message I p b)).past _ op).trans pa
  · rw [← id, pb, before]
  · rw [← id]
    rfl
  · exact (show d.rank = p.rank+1 from nextId_insert _).trans (congrArg Nat.succ id)
  · exact Cost.Path.Scope.stable index b (Round.message I p b)
  · have idx : d.index b (p.count b+1) = some p.rank := p.index_new _ _
    rw [count, id] at idx
    exact idx
  · change g.rank ∈ p.advance b a
    rw [Public.Group.advance, ite_eq_right (Ne.symm nb)]
    change g.rank ∈ g.advance a a
    rw [Public.Group.advance, ite_eq_left rfl]
    exact Finset.mem_insert_self _ _
  · change g.rank+1 ∈ p.advance b b
    rw [Public.Group.advance, ite_eq_left rfl, id]
    exact Finset.mem_insert_self _ _
  · intro x hx
    have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (eq ▸ hx)
    have gone : g.rank ∉ p.inbox x := by
      rw [show p.inbox x = g.inbox x from ite_eq_right ne]
      exact fun hx ↦ early (g.sub _ hx)
    change g.rank ∉ p.advance b x
    rw [Public.Group.advance]
    split
    · rw [id]
      exact fun hm ↦ (Finset.mem_insert.mp hm).elim (by omega) gone
    · exact gone
  · intro x hx
    have ne : x ≠ b := fun eq ↦ nb (eq.symm.trans (List.mem_singleton.mp hx))
    change g.rank+1 ∉ p.advance b x
    rw [Public.Group.advance, ite_eq_right ne, ← id]
    exact fun hm ↦ later (p.sub _ hm)

structure Joined (a b : U) (xs : List U) (v : View) (e : Nat) (g : Public.Group U P) : Prop
    extends Parallel (a :: b :: xs) v e g where
  distinct : (a :: b :: xs).Nodup
  sync : ∀ x ∈ a :: b :: xs, g.inbox x = g.seen

theorem join (h : Pending a b xs v e g) :
    ∃ d, Run I k (some g, used a b e) (exchange a b xs e)
      (some d, used a b e) (exchangeLog a b xs e) ∧ Joined a b xs v e d := by
  have distinct := List.nodup_cons.mp h.distinct
  have second := List.nodup_cons.mp distinct.2
  have skip : (a :: xs).Nodup :=
    List.nodup_cons.mpr ⟨fun mem ↦ distinct.1 (List.mem_cons_of_mem _ mem), second.2⟩
  have left (x : U) (mem : x ∈ b :: xs) : g.ready x e = true :=
    h.toActive.ready (List.mem_cons_of_mem _ mem) h.firstMem h.left (h.freshA x mem)
  let d := spread g e h.firstMem (b :: xs)
  have mid : Parallel (a :: b :: xs) v e d := h.toParallel.spread h.firstMem _
  have done := spread.run I k (used a b e) h.firstMem h.findA distinct.2 left
  have old : ∀ x, g.inbox x ⊆ d.inbox x := by
    intro x
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x]
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have all (x : U) (mem : x ∈ a :: b :: xs) : e ∈ d.inbox x := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact old x h.mineA
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x, ite_eq_left mem]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have right (x : U) (mem : x ∈ a :: xs) : d.ready x (e+1) = true := by
    have inside : x ∈ a :: b :: xs := by simp at mem ⊢; tauto
    apply mid.toActive.ready inside mid.secondMem mid.right
    rw [show d.inbox x = _ from spread.inbox h.firstMem (b :: xs) x]
    split
    · rw [Finset.mem_union, DAG.atEvent, h.left, Finset.mem_insert]
      exact fun hm ↦ hm.elim (h.freshB _ mem)
        (fun a ↦ a.elim (Nat.succ_ne_self _) h.outside)
    · exact h.freshB _ mem
  have find : d.index b 1 = some (e+1) :=
    (spread.index h.firstMem (b :: xs) b 1).trans h.findB
  have both := spread.run I k (used a b e) mid.secondMem find skip right
  let z := spread d (e+1) mid.secondMem (a :: xs)
  have post : Parallel (a :: b :: xs) v e z := mid.spread mid.secondMem _
  refine ⟨z, done.append both, post, h.distinct, ?_⟩
  intro x hx
  have keep : d.inbox x ⊆ z.inbox x := by
    rw [show z.inbox x = _ from spread.inbox mid.secondMem (a :: xs) x]
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have last : e+1 ∈ z.inbox x := by
    by_cases eq : x = b
    · subst x
      exact keep (old b h.mineB)
    have mem : x ∈ a :: xs := by simpa [eq] using hx
    rw [show z.inbox x = _ from spread.inbox mid.secondMem (a :: xs) x, ite_eq_left mem]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  apply Finset.Subset.antisymm (z.sub _)
  rw [post.whole]
  exact Finset.insert_subset last (Finset.insert_subset (keep (all x hx)) (post.received x hx))

namespace Joined

variable (r : Nat) (h : Joined a b xs v e g)

include h

theorem aWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox a)
    (e+2) r := by
  have ne : a ≠ b := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : g.rank = e+2 := h.next
  rw [← eq]
  refine ⟨?_, fun j lt ↦ ?_⟩
  · rw [finish, rotate.other _ _ _ _ ne, rotate.inbox, h.sync a List.mem_cons_self]
  · have left := rotate.past I g a lt
    rw [h.sync a List.mem_cons_self] at left
    exact ((rotate.old I _ b r).past _ (rotate.issued I g a lt)).trans left

theorem bWindow : Window (finish I a b g r).net.dag g.seen ((finish I a b g r).inbox b)
    (e+2+r) r := by
  have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have eq : (rotate I g a r).rank = e+2+r :=
    (rotate.rank I g a r).trans (congrArg (· + r) h.next)
  have initial : (rotate I g a r).inbox b = g.seen :=
    (rotate.other I g a r ne).trans (h.sync b (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← eq, finish, rotate.inbox, initial]
  refine ⟨rfl, fun j lt ↦ ?_⟩
  rw [rotate.past I _ b lt, initial]

theorem concurrent :
    Concurrent (finish I a b g r).net.dag e (e+1) := by
  have kept := finish.old I a b g r
  rw [Concurrent, kept.past _ h.firstMem, kept.past _ h.secondMem]
  exact h.toParallel.concurrent

end Joined

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
