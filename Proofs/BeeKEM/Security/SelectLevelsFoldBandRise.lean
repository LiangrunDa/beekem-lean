module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandPrior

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

noncomputable def newest (N : Network U P) (v : View) := removed N v ∩ N.dag.batch v

noncomputable def lastPairs (N : Network U P) (ops : Nat → Action U P)
    (M : Finset U) (v : View) :=
  (pairs N ops M v).filter fun z ↦ z.1 ∈ N.dag.batch v

omit [DecidableEq U] in
theorem current_record {p : Nat × U} (hit : p ∈ lastPairs N ops M v) :
    p.1 ∈ newest N v := by
  rcases p with ⟨c,u⟩
  obtain ⟨hp,hc⟩ := mem_filter.mp hit
  exact mem_inter.mpr ⟨(mem_pairs.mp hp).1,hc⟩

omit [DecidableEq U] in
theorem assemble (hs : v.Nonempty) :
    rank N ops M v ≤ rank N ops M (N.dag.prior v) +
      ((newest N v).card + (lastPairs N ops M v).card) := by
  classical
  have bar := Barrier.split_of_nonempty N.dag hs
  have drop : removed N v ⊆ removed N (N.dag.prior v) ∪ newest N v := by
    intro c hc
    by_cases old : c ∈ N.dag.prior v
    · exact mem_union_left _ (previous_removed bar old hc)
    have inB : c ∈ N.dag.batch v := by
      rw [← prior_diff_batch]
      exact mem_sdiff.mpr ⟨(mem_removed.mp hc).1,old⟩
    exact mem_union_right _ (mem_inter.mpr ⟨hc,inB⟩)
  have more : pairs N ops M v ⊆ pairs N ops M (N.dag.prior v) ∪ lastPairs N ops M v := by
    rintro ⟨c,u⟩ hit
    by_cases old : c ∈ N.dag.prior v
    · exact mem_union_left _ (previous_invite bar old hit)
    have inB : c ∈ N.dag.batch v := by
      rw [← prior_diff_batch]
      exact mem_sdiff.mpr ⟨(mem_removed.mp (mem_pairs.mp hit).1).1,old⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hit,inB⟩)
  unfold rank
  rw [Nat.add_add_add_comm]
  exact Nat.add_le_add ((card_le_card drop).trans (card_union_le ..))
    ((card_le_card more).trans (card_union_le ..))

variable (honest : N.Honest K ops all) (sub : v ⊆ all) (cl : N.dag.Closed v)
    (pool : Contains N v S) (size : S.card ≤ n+1)
include honest sub cl pool size

theorem fiber (hc : c ∈ newest N v) :
    ((lastPairs N ops M v).filter fun z ↦ z.1 = c).card ≤ n := by
  obtain ⟨gone,late⟩ := mem_inter.mp hc
  obtain ⟨_,y,del,_⟩ := mem_removed.mp gone
  have known := pool.target honest sub cl late del
  refine le_trans (b := (S.erase y).card) ?_
    (Nat.le_of_succ_le_succ ((card_erase_add_one known).trans_le size))
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨e,u⟩ hit
    obtain ⟨pair,eq⟩ := mem_filter.mp hit
    change e = c at eq
    subst e
    obtain ⟨_,_,a,ha,_,who,co,x,add,rem,_⟩ := mem_pairs.mp (mem_filter.mp pair).1
    obtain rfl := same_target rem del
    rw [← who]
    exact mem_erase.mpr ⟨other_target honest sub ha add,
      pool.author honest sub cl (co.same_batch late)⟩
  intro p hp p' hp' eq
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) eq

theorem last_bound :
    (lastPairs N ops M v).card ≤ (newest N v).card * n := by
  rw [Nat.mul_comm]
  exact card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ h ↦ current_record h)
    n (fun _ h ↦ fiber honest sub cl pool size h)

theorem rise (hs : v.Nonempty) : rank N ops M v ≤
    rank N ops M (N.dag.prior v) + (newest N v).card * (n+1) := by
  refine (assemble hs).trans (Nat.add_le_add le_rfl ?_)
  rw [Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add (last_bound honest sub cl pool size) le_rfl

end Bands

end Proofs.BeeKEM.Security.Proximity
