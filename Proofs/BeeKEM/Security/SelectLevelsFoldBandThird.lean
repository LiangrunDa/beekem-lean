module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandScope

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

theorem three (honest : N.Honest K ops all) (auth : Authored N ops all)
    (sub : s ⊆ all) (cl : N.dag.Closed s) (pool : Contains N s S)
    (hi : i ∈ N.dag.batch s) (up : N.msg i = .update u m ds)
    (hj : j ∈ N.dag.batch s) (ji : j < i) (no : j ∉ N.dag.past i)
    (fixed : Fixed u (N.msg j)) (change : N.isUpdate j = false) : 3 ≤ S.card := by
  by_contra small
  have two : S.card ≤ 2 := by omega
  have mem := sub (N.dag.batch_sub _ hj)
  have eq := update_author honest (sub (N.dag.batch_sub _ hi)) up
  have inU := eq ▸ pool.author honest sub cl hi
  have inA := pool.author honest sub cl hj
  obtain ⟨enabled,send⟩ := honest _ mem
  have other := auth.other _ mem
  apply no
  apply auth.order _ mem _ (sub (N.dag.batch_sub _ hi)) ji
  rw [eq]
  rw [Network.isUpdate,send] at change
  rw [send] at fixed
  cases he : ops j with
  | add a y k =>
    rw [he] at fixed enabled inA
    have ok : a ≠ y := by
      rintro rfl
      exact Option.ne_none_iff_exists'.mpr enabled.1 enabled.2
    exact Within.two two inA inU (pool.added j hj y (by rw [send,he]; exact rfl)) ok fixed.1
  | remove a y =>
    rw [he] at fixed other inA
    have inY := pool.target honest sub cl hj (x := y) (by rw [send,he]; exact rfl)
    exact Within.two two inA inU inY other fixed.2
  | update => simp [he,Action.send] at change

end Bands

end Proofs.BeeKEM.Security.Proximity
