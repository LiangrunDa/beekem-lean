module

public import Proofs.BeeKEMVariants.D1.Stage.Book
public import Proofs.BeeKEMVariants.D1.History.Use

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Replay
variable {α : Type} {T : Tree (Q*(M+1)) α} {d : Env (Q*(M+1)) α}
    {f : Fin Q → Bool} {z : Fin Q} {db : Book Q M} {v : Version Q M}

def Version.addresses (v : Version Q M) (f : Fin Q → Bool) (z : Fin Q) :=
  rename (project M f z) ∘ v.nodes

def Saved (T : Tree (Q*(M+1)) α) (d : Env (Q*(M+1)) α)
    (f : Fin Q → Bool) (z : Fin Q) (b : Addr Q M)
    (g : Variants.C1.History (Fin M)) (db : Book Q M) : Prop :=
  ∀ j ∈ g.seen, Archive T d b (db j).n ((db j).addresses f z)

def Prepared (T : Tree (Q*(M+1)) α) (d : Env (Q*(M+1)) α)
    (f : Fin Q → Bool) (z q : Fin Q) (u : Version Q M) : Prop :=
  Plan T d q u.n u.dirty (u.addresses f z)

theorem reset_plan (p : lookup f g.rank = some q) :
    Prepared T d f z q (reset q g a) := by
  let xs := listAt (g.publish a) (post g a)
  have c := (Version.size (g := g.publish a) (s := post g a) (reset_ok (q := q)))
  apply project_rebuild z (show xs.length ≤ M from c)
  intro j hj
  have lt : j-xs.length < xs.length := by rw [leaf_iff] at hj; omega
  let i := xs[j-xs.length]'lt
  have mem : i ∈ after g a :=
    (show xs.toFinset = after g a from (listAt_spec _).2) ▸
      (List.mem_toFinset.mpr (List.getElem_mem lt))
  obtain ⟨x,act,e⟩ := mem_after.mp mem
  have known : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  obtain ⟨r,le,ok⟩ := lookup_source known p act
  rw [e] at ok
  refine ⟨i,r,?_,ok,le⟩
  change (Roster.base (tag Q M) xs) j = _
  rw [Roster.base,List.getElem?_eq_getElem lt]
  rfl

theorem edit_plan {j : ℕ} {c : Change}
    (old : Archive T d (member M q) v.n (v.addresses f z))
    (born : lookup f j = some q) (legal : Legal v.n c) (nm : (edit q j v c).n ≤ M) :
    Prepared T d f z q (edit q j v c) := by
  unfold Prepared Version.addresses
  cases c with
  | keep =>
    refine ⟨nm,old.wired,?_,?_,fun i hi _ ↦ old.saved i hi⟩
    · intro i hi
      obtain ⟨x,eq,hk,h⟩ := old.leaf i hi
      exact ⟨x,eq,hk,h.le⟩
    · intro i _ hi
      exact False.elim (Finset.notMem_empty i hi)
  | grow =>
    dsimp only [edit]
    rw [rename_grow,project_tag M z born,project_names]
    exact old.grow nm
  | replace i =>
    dsimp only [edit]
    rw [rename_rotate,project_tag M z born,project_names]
    exact old.rotate nm legal
  | shrink i =>
    dsimp only [edit]
    rw [rename_shrink,project_names]
    exact old.shrink nm legal

theorem publish_plan (cat : Catalog g db) (p : Permit g creator r a)
    (ar : Saved T d f z (member M q) g db) (born : lookup f g.rank = some q) :
    Prepared T d f z q (publish db q g a) := by
  unfold publish
  split
  · rename_i v old
    obtain ⟨fit,h⟩ := edit_ok q p (cat.get old)
    apply edit_plan _ born h (Version.size (g := g.publish a) (s := post g a) fit)
    obtain ⟨j,hj,_,rfl⟩ := sourced old
    exact ar _ hj
  exact reset_plan born

theorem Prepared.equal_ref {i : ℕ} {z' : Fin Q} {f' : Fin Q → Bool}
    (p : Prepared T d f z q v) (fit : v.ok (after g a)) (born : lookup f g.rank = some q)
    (same : ∀ u ≤ q, f u = f' u) (pos : 0 < i) (lt : i < 2*v.n) :
    ref ((v.addresses f' z') i) = ref ((v.addresses f z) i) := by
  unfold Prepared Version.addresses at p
  simp only [Version.addresses,Function.comp_apply]
  by_cases inside : i < v.n
  · have hi : i ∈ parents v.n := Finset.mem_Ico.mpr ⟨pos,inside⟩
    obtain ⟨b,eq⟩ := fit.wired i hi
    have k := (p.timed pos lt).1
    cases b with
    | inr b => rw [eq]; rfl
    | inl j =>
      simp only [Function.comp_apply,eq,rename,ref,kind,project,member_role] at k
      contradiction
  have hv := leaf_iff.mpr ⟨le_of_not_gt inside,lt⟩
  obtain ⟨b,eq⟩ := fit.atomic i hv
  obtain ⟨j,hj,rfl⟩ := (fit.exacts b).mp ⟨i,hv,(fit.leaf_dep hv).mpr eq⟩
  obtain ⟨_,act,e⟩ := mem_after.mp hj
  have known : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  obtain ⟨u,le,h⟩ := lookup_source known born act
  rw [e] at h
  rw [eq,rename,rename,project_tag M z h,project_tag M z'
    (lookup_agree h (fun _ lb ↦ same _ (lb.trans le)))]

theorem Prepared.read_parent {i : ℕ} {f' : Fin Q → Bool} {z' : Fin Q}
    (p : Prepared T d f z q v) (fit : v.ok (after g a)) (born : lookup f g.rank = some q)
    (same : ∀ u ≤ q, f u = f' u) (hi : i ∈ parents v.n) (r : Bool) :
    ref ((v.addresses f' z') (side i r)) = ref ((v.addresses f z) (side i r)) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hi
  apply p.equal_ref fit born same <;> cases r <;> simp [side] <;> omega

theorem Saved.later {b b' : Addr Q M} (ar : Saved T d f z b g db) (le : b ≤ b') :
    Saved T d f z b' g db :=
  fun _ mem ↦ (ar _ mem).keep le (fun _ _ _ ↦ rfl)

theorem Saved.receive {b : Addr Q M} (ar : Saved T d f z b g db) (u : Fin M) (i : ℕ) :
    Saved T d f z b (g.receive u i) db :=
  fun j mem ↦ ar j mem

theorem Saved.send {b : Addr Q M} (ar : Saved T d f z b g db)
    (p : Archive T d b v.n (v.addresses f z)) (a : Variants.C1.Event (Fin M)) :
    Saved T d f z b (g.publish a) (Function.update db g.rank v) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | mem
  · rw [Function.update_self]
    exact p
  rw [Function.update_of_ne (g.before mem).ne]
  exact ar _ mem

end BeeKEMVariants.Dynamic.Stage
