module

public import Proofs.BeeKEM.Security.LiveRejoinReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave

variable {U : Type} {P : Suite}

def send (c : U → Nat) (xs : List U) : List (Request U) :=
  xs.flatMap fun u ↦ request u (c u)

def records (c : U → Nat) (e : Nat) (xs : List U) : List (Query U) :=
  (xs.zipIdx e).flatMap fun (u,i) ↦ receipt u (c u) i

variable [DecidableEq U] {a x : U} {c : U → Nat} {xs us : List U}
    {v : View} {e i : Nat} {g : Public.Group U P}

def spent (c : U → Nat) (xs : List U) : Finset (U × Nat) :=
  (xs.map fun u ↦ (u,c u)).toFinset

structure Pending (v : View) (c : U → Nat) (u : U) (i : Nat) (g : Public.Group U P) : Prop where
  mem : i ∈ g.seen
  fresh : i ∉ v
  prior : g.net.dag.past i = v
  index : g.index u (c u) = some i
  mine : i ∈ g.inbox u
  absent : ∀ x, x ≠ u → i ∉ g.inbox x

structure Staged (v : View) (us : List U) (c : U → Nat) (e : Nat) (xs : List U)
    (g : Public.Group U P) : Prop where
  active : Rejoin.Active v us g
  rank : g.rank = e + xs.length
  covered : ∀ i ∈ g.seen, i ∉ v → ∃ u, (u,i) ∈ xs.zipIdx e
  pending : ∀ u i, (u,i) ∈ xs.zipIdx e → Pending v c u i g
  ready : ∀ u ∈ us, u ∉ xs → g.count u + 1 = c u ∧ g.inbox u = v

variable (I : Public.Inputs U P) (k : Nat)

theorem Pending.still (h : Pending v c a i g) (x : U) : Pending v c a i (Round.post I g x) := by
  have lt : i < g.rank := lt_nextId h.mem
  have same (y : U) : i ∈ (Round.post I g x).inbox y ↔ i ∈ g.inbox y := by
    change i ∈ g.advance x y ↔ _
    rw [Public.Group.advance]
    split
    · exact Finset.mem_insert.trans (or_iff_right lt.ne)
    · rfl
  exact ⟨Finset.mem_insert_of_mem h.mem, h.fresh,
    ((g.unchanged x (Round.message I g x)).past _ h.mem).trans h.prior,
    Cost.Path.Scope.stable h.index x _, (same a).mpr h.mine,
    fun y ne mem ↦ h.absent y ne ((same y).mp mem)⟩

theorem Staged.next (h : Staged v us c e xs g) (mem : a ∈ us) (out : a ∉ xs) :
    Staged v us c e (xs ++ [a]) (Round.post I g a) := by
  obtain ⟨ctr, box⟩ := h.ready a mem out
  have fresh : g.rank ∉ g.seen := nextId_fresh _
  have latest : Pending v c a (e + xs.length) (Round.post I g a) := by
    rw [← h.rank]
    refine ⟨Finset.mem_insert_self _ _, fun hv ↦ fresh (h.active.base hv),
      (show (Round.post I g a).net.dag.past g.rank = g.inbox a from parents_new _ _ _).trans box,
      ?_, ?_, ?_⟩
    · rw [← ctr]; exact g.index_new a _
    · change g.rank ∈ g.advance a a
      rw [Public.Group.advance, ite_eq_left rfl]
      exact Finset.mem_insert_self _ _
    · intro y ne hit
      change g.rank ∈ g.advance a y at hit
      rw [Public.Group.advance, ite_eq_right ne] at hit
      exact fresh (g.sub _ hit)
  refine ⟨h.active.post I mem, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← h.rank]
    exact nextId_insert _
  · intro j seen outside
    rw [List.zipIdx_append, List.zipIdx_singleton]
    rcases Finset.mem_insert.mp seen with rfl | old
    · exact ⟨a, List.mem_append_right _ (by simp [h.rank])⟩
    obtain ⟨u, hu⟩ := h.covered j old outside
    exact ⟨u, List.mem_append_left _ hu⟩
  · intro u j hit
    rw [List.zipIdx_append, List.zipIdx_singleton, List.mem_append, List.mem_singleton] at hit
    rcases hit with old | now
    · exact (h.pending _ _ old).still I a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj now
    exact latest
  · intro u hu outside
    have ne : u ≠ a := fun eq ↦ outside (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨count, prior⟩ := h.ready u hu (fun hit ↦ outside (List.mem_append_left _ hit))
    exact ⟨(congrArg Nat.succ (other_count ne (Round.message I g a))).trans count,
      (show (Round.post I g a).inbox u = g.inbox u from ite_eq_right ne).trans prior⟩

theorem stage (active : Rejoin.Active v us g) (rank : g.rank = e) (v0 : g.seen = v)
    (before : ∀ u ∈ us, g.count u + 1 = c u ∧ g.inbox u = v)
    (good : xs.Nodup) (sub : xs ⊆ us) :
    ∃ d, Run I k (some g, ∅) (send c xs) (some d, spent c xs) (records c e xs) ∧
      Staged v us c e xs d := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨g, ?_, active, rank, ?_, ?_, fun u hu _ ↦ before u hu⟩
    · simp only [send, records, spent, List.map_nil, List.toFinset_nil, List.zipIdx_nil,
        List.flatMap_nil]
      exact Run.nil _ _ _
    · intro j hj out; exact (out (v0 ▸ hj)).elim
    · intro _ _ hit; contradiction
  | append_singleton xs a ih =>
    obtain ⟨prev, _, sep⟩ := List.nodup_append.mp good
    have out : a ∉ xs := fun ha ↦ sep a ha a List.mem_cons_self rfl
    have mem : a ∈ us := sub (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨d, trace, h⟩ := ih prev (fun {_} hx ↦ sub (List.mem_append_left _ hx))
    have free : (a,c a) ∉ spent c xs := by
      intro used
      obtain ⟨x, hx, same⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      exact out ((Prod.mk.inj same).1 ▸ hx)
    have hit := query I k (spent c xs) (h.active.member mem) (h.ready a mem out).1 free
    rw [h.rank] at hit
    have claimed : spent c (xs ++ [a]) = insert (a,c a) (spent c xs) := by
      ext y
      simp [spent]
    rw [send, List.flatMap_append, List.flatMap_singleton, claimed, records,
      List.zipIdx_append, List.zipIdx_singleton, List.flatMap_append, List.flatMap_singleton]
    exact ⟨_, trace.append hit, h.next I mem out⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
