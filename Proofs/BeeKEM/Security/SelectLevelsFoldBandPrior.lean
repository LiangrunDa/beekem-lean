module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandMembers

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

theorem previous_pair (bar : Barrier g s v) (hc : c ∈ s) (co : TogetherIn g v a c) :
    TogetherIn g s a c := by
  obtain ⟨b,sub,ha,last⟩ := co
  exact ⟨b,take_batch bar sub hc last,ha,last⟩

theorem exchange (co : TogetherIn g s a c) : TogetherIn g s c a := by
  obtain ⟨b,sub,ha,hc⟩ := co
  exact ⟨b,sub,hc,ha⟩

theorem previous_mem (bar : Barrier g s v) (hc : c ∈ s) (co : TogetherIn g v a c) : a ∈ s := by
  obtain ⟨b,sub,ha,_⟩ := previous_pair bar hc co
  exact sub (g.batch_sub _ ha)

omit [DecidableEq U] in
theorem previous_removed (bar : Barrier N.dag s v) (hc : c ∈ s) (hit : c ∈ removed N v) :
    c ∈ removed N s := by
  obtain ⟨_,y,rem,i,hi,up,ci,miss⟩ := mem_removed.mp hit
  rcases miss with no|⟨a,ha,ac,add,no⟩
  · have here : i ∈ s := Classical.byContradiction fun absent ↦ no (bar.prior i hi absent hc)
    exact mem_removed.mpr ⟨hc,y,rem,i,here,up,ci,.inl no⟩
  have old := earlier bar hc ha ac.le
  have here : i ∈ s := Classical.byContradiction fun absent ↦ no (bar.prior i hi absent old)
  exact mem_removed.mpr ⟨hc,y,rem,i,here,up,ci,.inr ⟨a,old,ac,add,no⟩⟩

omit [DecidableEq U] in
theorem previous_invite (bar : Barrier N.dag s v) (hc : c ∈ s) (hit : (c,u) ∈ pairs N ops S v) :
    (c,u) ∈ pairs N ops S s := by
  obtain ⟨gone,hu,a,ha,ac,who,co,y,add,rem,free⟩ := mem_pairs.mp hit
  exact mem_pairs.mpr ⟨previous_removed bar hc gone,hu,a,earlier bar hc ha ac.le,ac,who,
    previous_pair bar hc co,y,add,rem,fun k hk ↦ free k (bar.sub hk)⟩

omit [DecidableEq U] in
theorem previous_rank (bar : Barrier N.dag s v) : rank N ops S s ≤ rank N ops S v :=
  rank_mono bar.sub fun _ hc _ hk kc _ ↦ .inl (earlier bar hc hk kc.le)

omit [DecidableEq U] in
theorem grade_bounds (cl : N.dag.Closed v) (hi : i ∈ N.dag.batch v)
    (up : N.isUpdate i = true) :
    rank N ops S (N.dag.prior v) ≤ rank N ops S (N.dag.atEvent i) ∧
      rank N ops S (N.dag.atEvent i) ≤ rank N ops S v := by
  have here := N.dag.batch_sub _ hi
  have le := N.dag.event_subset cl here
  have bar := Barrier.split_of_nonempty N.dag (show v.Nonempty from ⟨_,here⟩)
  exact ⟨previous_rank (bar.restrict
    (fun _ h ↦ mem_insert_of_mem (N.dag.before_batch h hi)) le),
    rank_mono le (covered here up)⟩

end Bands

end Proofs.BeeKEM.Security.Proximity
