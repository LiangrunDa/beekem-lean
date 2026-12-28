module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartAll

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

open Departures

theorem compose (small : Barrier g z s) (big : Barrier g s v) : Barrier g z v := by
  refine ⟨small.sub.trans big.sub,?_⟩
  intro a ha out
  by_cases inside : a ∈ s
  · exact small.prior a inside out
  exact small.sub.trans (big.prior a ha inside)

theorem earlier (bar : Barrier g s v) (ha : a ∈ s) (hj : j ∈ v) (le : j ≤ a) : j ∈ s := by
  by_contra no
  exact le.not_gt (g.ranked (bar.prior j hj no ha))

theorem closed (bar : Barrier g s v) (cl : g.Closed v) : g.Closed s :=
  fun a ha _ hj ↦ earlier bar ha (cl a (bar.sub ha) hj) (g.ranked hj).le

theorem locate (g : DAG) (hc : c ∈ v) : ∃ s, Barrier g s v ∧ c ∈ g.batch s := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases now : c ∈ g.batch v
    · exact ⟨v,⟨Subset.refl _,fun _ hi no ↦ (no hi).elim⟩,now⟩
    have old := (mem_union.mp (show c ∈ g.prior v ∪ g.batch v by rwa [g.partition])).resolve_right now
    have hs : v.Nonempty := ⟨_,hc⟩
    obtain ⟨s,bar,last⟩ := ih _ (g.prior_lt hs) old
    exact ⟨s,compose bar (Barrier.split_of_nonempty g hs),last⟩

theorem take_batch (bar : Barrier g s v) (sub : z ⊆ v) (hc : c ∈ s)
    (last : c ∈ g.batch z) : z ⊆ s := by
  have cut : Barrier g (z ∩ s) z := by
    refine ⟨inter_subset_left,?_⟩
    intro a ha no j hj
    exact bar.prior a (sub ha) (fun p ↦ no (mem_inter.mpr ⟨ha,p⟩)) (mem_inter.mp hj).2
  by_contra out
  have ne : z ≠ z ∩ s := fun eq ↦ out (eq ▸ inter_subset_right)
  exact (mem_sdiff.mp (cut.batch_sub ne last)).2 (mem_inter.mpr ⟨g.batch_sub z last,hc⟩)

theorem companion (bar : Barrier g s v) (hc : c ∈ g.batch s)
    (co : TogetherIn g v a c) : a ∈ g.batch s := by
  obtain ⟨z,sub,ha,hz⟩ := co
  have inc := take_batch bar sub (g.batch_sub _ hc) hz
  exact TogetherIn.same_batch ⟨z,inc,ha,hz⟩ hc

theorem concurrent (bar : Barrier g s v) (hi : i ∈ g.batch s)
    (ha : a ∈ v) (lt : a < i) (no : a ∉ g.past i) : a ∈ g.batch s := by
  rw [← prior_diff_batch]
  exact mem_sdiff.mpr ⟨earlier bar (g.batch_sub _ hi) ha lt.le,fun old ↦ no (g.before_batch old hi)⟩

theorem between (bar : Barrier g s v) (hi : i ∈ g.batch s) (ha : a ∈ g.batch s)
    (hc : c ∈ v) (ac : a < c) (ci : c < i) : c ∈ g.batch s :=
  mem_filter.mpr ⟨earlier bar (g.batch_sub _ hi) hc ci.le,(mem_filter.mp ha).2.trans ac.le⟩

end Bands

end Proofs.BeeKEM.Security.Proximity
