module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandSelect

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
variable {G : View}

noncomputable def grades (N : Network U P) (ops : Nat → Action U P)
    (M : Finset U) (v G : View) : View :=
  (v ∩ G).image fun j ↦ rank N ops M (N.dag.atEvent j)

omit [DecidableEq U] in
theorem mem_grades :
    k ∈ grades N ops M v G ↔ ∃ j ∈ v, j ∈ G ∧ rank N ops M (N.dag.atEvent j) = k := by
  simp only [grades,mem_image,mem_inter,and_assoc]

omit [DecidableEq U] in
theorem split_grades : grades N ops M v G ⊆
    grades N ops M (N.dag.prior v) G ∪ grades N ops M (N.dag.batch v) G := by
  intro e he
  obtain ⟨j,hj,good,eq⟩ := mem_grades.mp he
  rw [← N.dag.partition v] at hj
  exact mem_union.mpr ((mem_union.mp hj).imp
    (fun mem ↦ mem_grades.mpr ⟨j,mem,good,eq⟩)
    (fun mem ↦ mem_grades.mpr ⟨j,mem,good,eq⟩))

omit [DecidableEq U] in
theorem grades_interval (cl : N.dag.Closed v) (sel : Selected N v G) :
    grades N ops M (N.dag.batch v) G ⊆ Icc (rank N ops M (N.dag.prior v)) (rank N ops M v) := by
  intro k hk
  obtain ⟨j,hj,good,rfl⟩ := mem_grades.mp hk
  exact mem_Icc.mpr (grade_bounds cl hj (sel j (N.dag.batch_sub _ hj) good).1)

variable (honest : N.Honest K ops all) (sub : v ⊆ all) (cl : N.dag.Closed v)
    (sel : Selected N v G) (loc : Local N v G n)
include honest sub cl sel loc

theorem last_grades (hj : j ∈ N.dag.batch v) (good : j ∈ G) :
    (grades N ops M (N.dag.batch v) G).card ≤ (newest N v).card * (n+2) := by
  obtain ⟨S,pool,len⟩ := loc v ⟨Subset.refl _,fun _ h e ↦ (e h).elim⟩ j hj good
  have non := card_pos.mpr (newest_nonempty sel hj good)
  have upper := rise (M := M) honest sub cl pool len ⟨_,N.dag.batch_sub _ hj⟩
  refine (card_le_card (grades_interval cl sel)).trans ?_
  rw [Nat.card_Icc,Nat.mul_succ _ (n+1)]
  omega

theorem grades_bound :
    (grades N ops M v G).card ≤ (used N v G).card * (n+2) := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases h : v.Nonempty
    · have lt := N.dag.prior_lt h
      have bar := Barrier.split_of_nonempty N.dag h
      have prev := ih _ lt (lt.1.trans sub) (N.dag.prior_closed cl) (sel.prefix bar) (loc.prefix bar)
      by_cases some : ∃ j ∈ N.dag.batch v, j ∈ G
      · obtain ⟨j,hj,good⟩ := some
        refine (card_le_card split_grades).trans ((card_union_le ..).trans
          ((Nat.add_le_add prev (last_grades honest sub cl sel loc hj good)).trans ?_))
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (used_card hj good)
      have inc : grades N ops M v G ⊆ grades N ops M (N.dag.prior v) G := by
        intro e he
        refine (mem_union.mp (split_grades he)).resolve_right ?_
        intro late
        obtain ⟨j,hj,yes,_⟩ := mem_grades.mp late
        exact some ⟨j,hj,yes⟩
      exact (card_le_card inc).trans (prev.trans
        (Nat.mul_le_mul_right _ (card_le_card (used_mono lt.1))))
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [grades]

end Bands

end Proofs.BeeKEM.Security.Proximity
