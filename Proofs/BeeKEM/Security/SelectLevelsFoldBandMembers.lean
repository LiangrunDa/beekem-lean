module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandLocate

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

open Finset

namespace Bands

variable {g : DAG} {z w : View}

structure Contains (N : Network U P) (s : View) (S : Finset U) : Prop where
  old : ∀ x, (N.materialize (N.dag.prior s)).Member x → x ∈ S
  added : ∀ j ∈ N.dag.batch s, ∀ x, (N.msg j).Adds x → x ∈ S

namespace Contains

variable (pool : Contains N s S) (honest : N.Honest K ops all) (sub : s ⊆ all)
include pool honest sub

theorem member (bar : Barrier N.dag (N.dag.prior s) z) (inc : z ⊆ s)
    (live : (N.materialize z).Member x) : x ∈ S := by
  by_contra out
  have absent (j) (hj : j ∈ z \ N.dag.prior s) : ¬ (N.msg j).Adds x := by
    have here : j ∈ N.dag.batch s := by
      rw [← prior_diff_batch]
      exact mem_sdiff.mpr ((mem_sdiff.mp hj).imp_left (@inc _))
    exact fun add ↦ out (pool.added j here x add)
  have near := self_near (Option.ne_none_iff_exists'.mpr live) 0
  have old := near.of_barrier honest (inc.trans sub) bar fun j hj ↦ ⟨absent j hj,absent j hj⟩
  exact out (pool.old _ (Option.ne_none_iff_exists'.mp old.live.1))

variable (cl : N.dag.Closed s) (hi : i ∈ N.dag.batch s)
include cl hi

theorem past (live : (N.materialize (N.dag.past i)).Member x) : x ∈ S := by
  have here := N.dag.batch_sub s hi
  have cut := Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_,here⟩)
  exact pool.member honest sub (cut.past cl (by rwa [prior_diff_batch])) (cl _ here) live

theorem event (live : (N.materialize (N.dag.atEvent i)).Member x) : x ∈ S := by
  have here := N.dag.batch_sub s hi
  have cut := Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_,here⟩)
  have le := N.dag.event_subset cl here
  exact pool.member honest sub (cut.restrict
    (fun _ h ↦ mem_insert_of_mem (N.dag.before_batch h hi)) le) le live

theorem author : (ops i).author ∈ S := by
  have enabled := (honest i (sub (N.dag.batch_sub _ hi))).1
  apply pool.past honest sub cl hi
  cases act : ops i <;> rw [act] at enabled
  · exact enabled.1
  · exact enabled.1
  · exact enabled

theorem target (rem : (N.msg i).Removes x) : x ∈ S := by
  obtain ⟨enabled,send⟩ := honest i (sub (N.dag.batch_sub _ hi))
  rw [send] at rem
  cases he : ops i <;> simp [he,Action.send,Message.Removes] at rem
  rw [he] at enabled
  subst x
  exact pool.past honest sub cl hi enabled.2

end Contains

end Bands

end Proofs.BeeKEM.Security.Proximity
