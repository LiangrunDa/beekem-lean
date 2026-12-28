module

public import Proofs.BeeKEM.Security.LiveIntervalStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave

variable {U : Type} {P : Suite} [DecidableEq U] {g : Public.Group U P}
    {a b : U} {xs : List U} {v : View} {e l : Nat} {users : List U}

theorem Prepared.fixed (h : Prepared a b xs l g) : Fixed g.seen (a :: b :: xs) g :=
  ⟨Finset.Subset.refl _, fun _ he out ↦ (out he).elim,
    fun x hx ↦ (h.members x).mpr hx, h.size, fun x hx ↦ (h.sync x hx).symm.subset⟩

structure Parallel (users : List U) (v : View) (e : Nat) (g : Public.Group U P) : Prop
    extends Fixed v users g where
  prior : e ∉ v
  outside : e+1 ∉ v
  left : g.net.dag.past e = v
  right : g.net.dag.past (e+1) = v
  whole : g.seen = insert (e+1) (insert e v)
  next : g.rank = e+2

namespace Parallel

variable (h : Parallel users v e g)
include h

theorem firstMem : e ∈ g.seen := by rw [h.whole]; simp

theorem secondMem : e+1 ∈ g.seen := by rw [h.whole]; simp

theorem concurrent : Concurrent g.net.dag e (e+1) := by
  rw [Concurrent, h.left, h.right]
  exact ⟨by omega, h.prior, h.outside⟩

theorem height :
    (g.net.materialize (g.net.dag.past e)).depth = Nat.clog 2 (users.length + 1) ∧
    (g.net.materialize (g.net.dag.past (e+1))).depth = Nat.clog 2 (users.length + 1) := by
  rw [h.left, h.right, (materialize_fits _ _).height, h.size]
  exact ⟨rfl, rfl⟩

theorem spread {i : Nat} (seen : i ∈ g.seen) (xs : List U) :
    Parallel users v e (Growing.spread g i seen xs) := by
  refine ⟨h.toFixed.spread seen xs, h.prior, h.outside, ?_, ?_,
    (Growing.spread.seen seen xs).trans h.whole, (Growing.spread.rank seen xs).trans h.next⟩
  · rw [Growing.spread.net, h.left]
  · rw [Growing.spread.net, h.right]

end Parallel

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

theorem fork (h : Prepared a b xs l g) :
    ∃ d, Run I k (some g, ∅) (pair a b (target l xs.length))
      (some d, used a b (target l xs.length)) (pairLog a b (target l xs.length)) ∧
      Pending a b xs g.seen (target l xs.length) d := by
  rw [← h.rank]
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  let p := Round.post I g a
  let d := Round.post I p b
  have hp : Fixed g.seen (a :: b :: xs) p := h.fixed.post I List.mem_cons_self
  have hd : Fixed g.seen (a :: b :: xs) d :=
    hp.post I (List.mem_cons_of_mem _ List.mem_cons_self)
  have id : p.rank = g.rank+1 := nextId_insert _
  have before : p.inbox b = g.seen :=
    (show p.inbox b = g.inbox b from ite_eq_right nb).trans
      (h.sync b (List.mem_cons_of_mem _ List.mem_cons_self))
  have count : p.count b = 0 := (other_count nb (Round.message I g a)).trans (h.others b nb)
  have index : p.index a (g.rank+1) = some g.rank := by
    simpa only [h.count, p, Round.post] using g.index_new a (Round.message I g a)
  have pa : p.net.dag.past g.rank = g.seen := h.toLeader.past (Round.message I g a)
  have pb : d.net.dag.past p.rank = p.inbox b := parents_new _ _ _
  have op : g.rank ∈ p.seen := Finset.mem_insert_self _ _
  have early : g.rank ∉ g.seen := nextId_fresh _
  have later : p.rank ∉ p.seen := nextId_fresh _
  have fresh : g.rank+1 ∉ g.seen := by
    rw [← id]
    exact fun hm ↦ later (Finset.mem_insert_of_mem hm)
  have ha := query I k ∅ h.member (congrArg Nat.succ h.count) (Finset.notMem_empty _)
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
    have ne : x ≠ b := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Ne.symm nb
      · exact fun eq ↦ (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).1 (eq ▸ hx)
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
    h.toFixed.ready (List.mem_cons_of_mem _ mem) h.firstMem h.left (h.freshA x mem)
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
    apply mid.toFixed.ready inside mid.secondMem mid.right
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

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
