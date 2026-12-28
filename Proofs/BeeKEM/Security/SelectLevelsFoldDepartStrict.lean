module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartPairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

open Finset
open scoped Finset

namespace Departures

variable (auth : Authored N ops all) (sub : v ⊆ all)
variable (up : N.isUpdate i = true)
include auth sub up

omit [DecidableEq U] in
theorem hidden_pair (ss : s ⊆ v) (closed : N.dag.Closed s) (hi : i ∈ N.dag.batch s)
    (ha : a ∈ N.dag.batch s) (ai : a < i) (no : a ∉ N.dag.past i)
    (hc : c ∈ N.dag.batch s) (ac : a < c) (rem : (N.msg c).Removes y)
    (fresh : ∀ e ∈ N.dag.batch s, e < a → (N.msg e).Adds y →
      ¬ (∀ k ∈ N.dag.batch s, e < k → k < a → ¬ (N.msg k).Removes y))
    (same : removed N (N.dag.atEvent i) = removed N v) :
    ¬ PriorInvite N ops (N.dag.atEvent i) c (ops a).author := by
  rintro ⟨e,he,ec,who,co,x,add,gone,free⟩
  have inc := N.dag.event_subset closed (N.dag.batch_sub s hi)
  have event := N.dag.event_closed i
  have ea : e < a := by
    rcases lt_trichotomy e a with early|eq|late
    · exact early
    · subst e
      exact (no ((mem_insert.mp he).resolve_left ai.ne)).elim
    have before := auth.order a (sub (ss (N.dag.batch_sub s ha))) e
      (sub (ss (inc he))) late who.symm
    exact (no ((mem_insert.mp (event e he before)).resolve_left ai.ne)).elim
  obtain rfl := same_target gone rem
  apply fresh e ((co.mono inc).same_batch hc) ea add
  intro k hk ek ka del
  have ok := covered (ss (N.dag.batch_sub s hi)) up
  have member := retained ok same (mem_insert_self _ _) (ss (N.dag.batch_sub s hk))
    (ka.trans ai) del
  exact free k member ek (ka.trans ac) del

theorem fewer_pairs (honest : N.Honest K ops all) (closed : N.dag.Closed v)
    (pool : Within N v S) (loss : Loss N v i)
    (same : removed N (N.dag.atEvent i) = removed N v) :
    pairs N ops S (N.dag.atEvent i) ⊂ pairs N ops S v := by
  obtain ⟨s,ss,cl,hi,a,ha,ai,no,gone|⟨y,add,⟨c,hc,ac,ci,rem⟩,fresh⟩⟩ := loss
  · obtain ⟨y,rem⟩ := gone
    have ok := covered (ss (N.dag.batch_sub s hi)) up
    have hit := retained ok same (mem_insert_self _ _) (ss (N.dag.batch_sub s ha)) ai rem
    exact (no ((mem_insert.mp hit).resolve_left ai.ne)).elim
  have inc := N.dag.event_subset cl (N.dag.batch_sub s hi)
  have ii := ss (N.dag.batch_sub s hi)
  have ok := covered ii up
  obtain ⟨l,hl,al,lc,del,clear⟩ := earliest ha hc ac rem
  have li := lc.trans_lt ci
  have mem := ss (N.dag.batch_sub s ha)
  have pair : (l,(ops a).author) ∈ pairs N ops S v := by
    have dropped : l ∈ removed N v := mem_removed.mpr ⟨ss (N.dag.batch_sub s hl),y,del,
      i,ii,up,li,.inr ⟨a,mem,al,add,no⟩⟩
    refine mem_pairs.mpr ⟨dropped,pool.author honest sub closed mem,
      a,mem,al,rfl,⟨s,ss,ha,hl⟩,y,add,del,?_⟩
    intro k hk ak kl remove
    have seen := retained ok same (mem_insert_self _ _) hk (kl.trans li) remove
    exact clear k (inc seen) ak kl remove
  refine ⟨pairs_mono (inc.trans ss) ok same,fun le ↦ ?_⟩
  exact hidden_pair auth sub up ss cl hi ha ai no hl al del fresh same (mem_pairs.mp (le pair)).2.2

end Departures

end Proofs.BeeKEM.Security.Proximity
