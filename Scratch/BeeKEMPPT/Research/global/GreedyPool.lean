import Mathlib.Data.List.Perm.Subperm

namespace Proofs.BeeKEM.Security.GreedyPool

variable {A B : Type} (f : A → B) {pool ds : List A} {ps : List B}

theorem cover (unique : ds.Nodup) (sub : ds ⊆ pool) (aligned : ds.map f = ps) :
    ps.Subperm (pool.map f) := by
  subst ps
  obtain ⟨l, perm, incl⟩ := unique.subperm sub
  exact ⟨l.map f, perm.map f, incl.map f⟩

variable [DecidableEq A] [DecidableEq B]

def pick : List A → List B → Option (List A)
  | _, [] => some []
  | available, p :: rest =>
    match available.find? (fun a ↦ decide (f a = p)) with
    | none => none
    | some a => (pick (available.erase a) rest).map (a :: ·)

omit [DecidableEq B] in

theorem take_head {p : B} {a : A} (mem : a ∈ pool) (key : f a = p)
    (matchable : (p :: ps).Subperm (pool.map f)) :
    ps.Subperm ((pool.erase a).map f) := by
  have rearrange := (List.perm_cons_erase mem).map f
  rw [List.map_cons, key] at rearrange
  exact (List.subperm_cons p).mp (matchable.trans rearrange.subperm)

theorem success (unique : pool.Nodup) (matchable : ps.Subperm (pool.map f)) :
    ∃ out, pick f pool ps = some out ∧ out.Nodup ∧ out ⊆ pool ∧ out.map f = ps := by
  induction ps generalizing pool with
  | nil => exact ⟨[], rfl, by simp, by simp, rfl⟩
  | cons p ps ih =>
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp (matchable.subset List.mem_cons_self)
    have found : (pool.find? (fun a ↦ decide (f a = p))).isSome =
        true := List.find?_isSome.mpr ⟨d, hd, by simp [eq]⟩
    obtain ⟨a, get⟩ := Option.isSome_iff_exists.mp found
    have amem := List.mem_of_find?_eq_some get
    have akey : f a = p := by simpa using List.find?_some get
    obtain ⟨out, done, nd, sub, aligned⟩ :=
      ih (unique.erase a) (take_head f amem akey matchable)
    refine ⟨a :: out, ?_, List.nodup_cons.mpr ⟨?_, nd⟩, ?_, ?_⟩
    · simp [pick, get, done]
    · exact fun h ↦ unique.not_mem_erase (sub h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | prev
      · exact amem
      exact List.mem_of_mem_erase (sub prev)
    · rw [List.map_cons, akey, aligned]

theorem from_witness (unique : pool.Nodup) (good : ds.Nodup) (sub : ds ⊆ pool)
    (aligned : ds.map f = ps) :
    ∃ out, pick f pool ps = some out ∧ out.Nodup ∧ out ⊆ pool ∧ out.map f = ps :=
  success f unique (cover f good sub aligned)

end Proofs.BeeKEM.Security.GreedyPool
