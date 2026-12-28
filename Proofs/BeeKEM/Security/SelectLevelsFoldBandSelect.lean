module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandRise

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

def Selected (N : Network U P) (v G : View) : Prop :=
  ∀ j ∈ v, j ∈ G → N.isUpdate j = true ∧ ∃ c ∈ removed N v, TogetherIn N.dag v c j

def Local (N : Network U P) (v G : View) (n : Nat) : Prop :=
  ∀ s, Barrier N.dag s v → ∀ j ∈ N.dag.batch s, j ∈ G →
    ∃ S, Contains N s S ∧ S.card ≤ n+1

noncomputable def used (N : Network U P) (v G : View) : View := by
  classical
  exact (removed N v).filter fun c ↦ ∃ j ∈ G, TogetherIn N.dag v c j

omit [DecidableEq U] in
theorem used_iff :
    c ∈ used N v G ↔ c ∈ removed N v ∧ ∃ j ∈ G, TogetherIn N.dag v c j := by
  classical
  rw [used,mem_filter]

omit [DecidableEq U] in
theorem Selected.prefix (sel : Selected N v G) (bar : Barrier N.dag s v) : Selected N s G := by
  intro j hj good
  obtain ⟨up,c,hc,pair⟩ := sel j (bar.sub hj) good
  exact ⟨up,c,previous_removed bar (previous_mem bar hj pair) hc,previous_pair bar hj pair⟩

theorem Local.prefix (loc : Local N v G n) (bar : Barrier N.dag s v) : Local N s G n :=
  fun z cut ↦ loc z (compose cut bar)

omit [DecidableEq U] in
theorem used_mono (sub : s ⊆ v) : used N s G ⊆ used N v G := by
  intro c h
  obtain ⟨gone,j,hj,pair⟩ := used_iff.mp h
  exact used_iff.mpr ⟨removed_mono sub gone,j,hj,pair.mono sub⟩

omit [DecidableEq U] in
theorem newest_nonempty (sel : Selected N v G) (hj : j ∈ N.dag.batch v)
    (good : j ∈ G) : (newest N v).Nonempty := by
  obtain ⟨_,c,hc,co⟩ := sel _ (N.dag.batch_sub _ hj) good
  exact ⟨c,mem_inter.mpr ⟨hc,co.same_batch hj⟩⟩

omit [DecidableEq U] in
theorem used_card (hj : j ∈ N.dag.batch v) (good : j ∈ G) :
    (used N (N.dag.prior v) G).card + (newest N v).card ≤ (used N v G).card := by
  have dis : Disjoint (used N (N.dag.prior v) G) (newest N v) := by
    rw [disjoint_left]
    intro c h₁ h₂
    have mem := (mem_removed.mp (used_iff.mp h₁).1).1
    exact N.dag.not_past c (N.dag.before_batch mem (mem_inter.mp h₂).2)
  rw [← card_union_of_disjoint dis]
  refine card_le_card (union_subset (used_mono (filter_subset ..)) ?_)
  intro c hc
  obtain ⟨gone,hb⟩ := mem_inter.mp hc
  exact used_iff.mpr ⟨gone,j,good,v,Subset.refl _,hb,hj⟩

end Bands

end Proofs.BeeKEM.Security.Proximity
