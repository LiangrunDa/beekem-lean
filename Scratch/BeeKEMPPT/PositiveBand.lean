module

public import Proofs.BeeKEM.Security.GeneralRosterLatest
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanMissing
public import Proofs.BeeKEM.Security.GeneralTimingPublished
public import Proofs.BeeKEM.Security.SelectLevelsFoldBandLocate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster
open Finset
variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {s : View} {c e r : Nat} {x : U} {p : P.PK}
  {z : Tags U} {ids : List Nat}
theorem pass_prev (log : Aligned y g qs) (sub : ∀ i ∈ ids, i ∈ y.seen)
    (value : pass qs z ids x = some (e+1)) :
    e ∈ ids ∨ z x = some (e+1) := by
  induction ids generalizing z with
  | nil => exact .inr value
  | cons j ids ih =>
    rcases ih (fun i hi ↦ sub i (List.mem_cons_of_mem j hi)) (z := push qs z j) value with h|h
    · exact .inl (List.mem_cons_of_mem _ h)
    rcases log.step (sub j List.mem_cons_self) h with eq|old
    · exact .inl (List.mem_cons.mpr (.inl (Nat.succ.inj eq)))
    exact .inr old.1
theorem stamp_after_remove (log : Aligned y g qs) (sub : s ⊆ y.seen)
    (value : replay g qs c s x = some (e+1)) :
    e ∈ s ∧ ∀ r ∈ s, (y.net.msg r).Removes x → r ∈ g.past e := by
  have graph := log.graph
  subst g
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [replay] at value
    split at value
    · rename_i hs
      have lt := y.net.dag.prior_lt hs
      have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
        fun _ hi ↦ sub (y.net.dag.batch_sub s ((mem_sort _).mp hi))
      simp only [batch] at value
      split at value
      · contradiction
      rename_i notDeleted
      have gone (r) (hr : r ∈ s) (del : (y.net.msg r).Removes x) : r ∈ y.net.dag.prior s := by
        rw [← y.net.dag.partition s] at hr
        apply (mem_union.mp hr).resolve_right
        intro hb
        apply notDeleted
        exact (log.removed _ part x).mpr (Batch.out_iff.mpr
          ⟨_,List.mem_map_of_mem (f := y.net.msg) ((mem_sort _).mpr hb),del⟩)
      rcases pass_prev log part value with right|left
      · have he := (mem_sort _).mp right
        exact ⟨y.net.dag.batch_sub s he,fun r hr del ↦ y.net.dag.before_batch (gone r hr del) he⟩
      obtain ⟨he,after⟩ := ih _ lt (lt.1.trans sub) left
      exact ⟨lt.1 he,fun r hr del ↦ after r (gone r hr del) del⟩
    · simp [start] at value

theorem active_partition (sub : s ⊆ y.seen) (hs : s.Nonempty)
    (live : (y.net.materialize s).Member x) :
    ((y.net.materialize (y.net.dag.prior s)).Member x ∨
      ∃ a ∈ y.net.dag.batch s, (y.net.msg a).Adds x) ∧
      ¬ ∃ r ∈ y.net.dag.batch s, (y.net.msg r).Removes x := by
  by_cases event : ∃ i ∈ s, s = y.net.dag.atEvent i
  · obtain ⟨i, hi, rfl⟩ := event
    obtain ⟨ok, eq⟩ := y.honest _ (sub hi)
    rw [Network.at_event, eq] at live
    have run : (Batch.applyOne (y.net.materialize (y.net.dag.past i)) (y.net.msg i)).Member x := by
      rw [eq, Tree.Member, Action.one_eq ok]
      exact live
    simpa only [DAG.prior_event,DAG.batch_event,mem_singleton,exists_eq_left] using
      (Batch.one_member ..).mp run
  · exact (Network.fork_membership (N := y.net) ⟨hs, fun i hi h ↦ event ⟨i,hi,h⟩⟩ _).mp live
theorem active_after_removals (sub : s ⊆ y.seen)
    (live : (y.net.materialize s).Member x)
    (gone : ∃ r ∈ s, (y.net.msg r).Removes x) :
    ∃ a ∈ s, (y.net.msg a).Adds x ∧
      ∀ r ∈ s, (y.net.msg r).Removes x → r ∈ y.net.dag.past a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨r,hr,del⟩ := gone
    have hs : s.Nonempty := ⟨r,hr⟩
    obtain ⟨alive,off⟩ := active_partition sub hs live
    have prior (k) (hk : k ∈ s) (rem : (y.net.msg k).Removes x) : k ∈ y.net.dag.prior s := by
      rw [← y.net.dag.partition s] at hk
      exact (mem_union.mp hk).resolve_right (fun hb ↦ off ⟨_,hb,rem⟩)
    rcases alive with old|⟨a,ha,add⟩
    · have lt := y.net.dag.prior_lt hs
      obtain ⟨a,ha,add,after⟩ := ih _ lt (lt.1.trans sub) old ⟨r,prior _ hr del,del⟩
      exact ⟨a,lt.1 ha,add,fun k hk rem ↦ after _ (prior _ hk rem) rem⟩
    · exact ⟨a,y.net.dag.batch_sub s ha,add,fun k hk rem ↦ y.net.dag.before_batch (prior _ hk rem) ha⟩

variable {b : View}
theorem stamp_barrier (log : Aligned y g qs) (sub : s ⊆ y.seen)
    (value : replay g qs c s x = some (e+1)) (bar : Barrier g b s) (hb : e ∈ b) :
    replay g qs c b x = some (e+1) := by
  have graph := log.graph
  subst g
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · exact eq ▸ value
    have hs : s.Nonempty := ⟨e,bar.sub hb⟩
    have lt := y.net.dag.prior_lt hs
    have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
      fun _ hi ↦ sub (y.net.dag.batch_sub s ((mem_sort _).mp hi))
    rw [replay,dite_eq_left hs] at value
    simp only [batch] at value
    split at value
    · contradiction
    rcases pass_prev log part value with right|left
    · exact ((mem_sdiff.mp (bar.batch_sub eq ((mem_sort _).mp right))).2 hb).elim
    · exact ih _ lt (lt.1.trans sub) left (bar.restrict (bar.le_prior eq) lt.1)

def oldCohort (y : Sample U P) (s b : View) (x : U) : Prop :=
  (y.net.materialize b).Member x ∧ (∀ r ∈ s, (y.net.msg r).Removes x → r ∈ b)

theorem birth_barrier (sub : s ⊆ y.seen) (live : (y.net.materialize s).Member x) :
    (∀ b, Barrier y.net.dag b s → oldCohort y s b x) ∨
    ∃ a ∈ s, (y.net.msg a).Adds x ∧
      (∀ r ∈ s, (y.net.msg r).Removes x → r ∈ y.net.dag.past a) ∧
      (∀ b, Barrier y.net.dag b s → a ∈ b → oldCohort y s b x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := y.net.dag.prior_lt hs
      obtain ⟨alive,off⟩ := active_partition sub hs live
      have prior (k) (hk : k ∈ s) (rem : (y.net.msg k).Removes x) : k ∈ y.net.dag.prior s := by
        rw [← y.net.dag.partition s] at hk
        exact (mem_union.mp hk).resolve_right (fun hb ↦ off ⟨_,hb,rem⟩)
      have carry (b) (bar : Barrier y.net.dag b s)
          (keep : Barrier y.net.dag b (y.net.dag.prior s) → oldCohort y (y.net.dag.prior s) b x) :
          oldCohort y s b x := by
        by_cases eq : s = b
        · subst b
          exact ⟨live,fun _ hk _ ↦ hk⟩
        obtain ⟨mem,gone⟩ := keep (bar.restrict (bar.le_prior eq) lt.1)
        exact ⟨mem,fun k hk rem ↦ gone _ (prior _ hk rem) rem⟩
      by_cases before : (y.net.materialize (y.net.dag.prior s)).Member x
      · rcases ih _ lt (lt.1.trans sub) before with orig|⟨a,ha,add,after,h⟩
        · exact .inl fun b bar ↦ carry b bar (orig b)
        · exact .inr ⟨a,lt.1 ha,add,fun k hk rem ↦ after _ (prior _ hk rem) rem,
            fun b bar inB ↦ carry b bar (fun prior ↦ h b prior inB)⟩
      obtain ⟨a,ha,add⟩ := alive.resolve_left before
      refine .inr ⟨a,y.net.dag.batch_sub s ha,add,
        fun k hk rem ↦ y.net.dag.before_batch (prior _ hk rem) ha,?_⟩
      intro b bar inB
      have eq : s = b := by
        by_contra ne
        exact (mem_sdiff.mp (bar.batch_sub ne ha)).2 inB
      subst b
      exact ⟨live, fun _ hr _ ↦ hr⟩
    · left
      intro b bar
      have eq := Finset.Subset.antisymm (show s ⊆ b from fun i hi ↦ (hs ⟨i,hi⟩).elim) bar.sub
      subst b
      exact ⟨live, fun _ hr _ ↦ hr⟩

theorem positive_birth (log : Aligned y g qs) (hc : c ∈ y.seen) (he : e ∈ y.seen)
    (rot : (y.net.msg e).Rotates x) :
    ∃ a, (a = 0 ∨ a ∈ g.past e ∧ (y.net.msg a).Adds x) ∧
      ∀ s ⊆ y.seen, g.Closed s → replay g qs c s x = some (e+1) →
        ∀ b, Barrier g b s → oldCohort y s b x ∨
          (a ∈ g.past e ∧ a ∈ s \ b ∧ (y.net.msg a).Adds x ∧
            ∀ r ∈ s, (y.net.msg r).Removes x → r ∈ g.past a) := by
  have graph := log.graph
  subst g
  obtain ⟨ok,msg⟩ := y.honest e he
  have live : (y.net.materialize (y.net.dag.past e)).Member x := by
    rw [msg] at rot
    cases act : y.ops e <;> simp only [act,Action.send,Message.Rotates] at rot
    subst x
    rw [act] at ok
    exact ok
  have born : ∃ a, (a = 0 ∨ a ∈ y.net.dag.past e ∧ (y.net.msg a).Adds x) ∧
      ∀ b, Barrier y.net.dag b (y.net.dag.past e) → oldCohort y (y.net.dag.past e) b x ∨
          (a ∈ y.net.dag.past e ∧ a ∉ b ∧ (y.net.msg a).Adds x ∧
            ∀ r ∈ y.net.dag.past e, (y.net.msg r).Removes x → r ∈ y.net.dag.past a) := by
    rcases birth_barrier (y.closed e he) live with h|⟨a,ha,add,after,h⟩
    · exact ⟨0,.inl rfl,fun b hb ↦ .inl (h b hb)⟩
    refine ⟨a,.inr ⟨ha,add⟩,fun b hb ↦ ?_⟩
    by_cases mem : a ∈ b
    · exact .inl (h b hb mem)
    · exact .inr ⟨ha,mem,add,after⟩
  obtain ⟨a,tag,born⟩ := born
  refine ⟨a,tag,?_⟩
  intro s sub cl val b bar
  obtain ⟨here,after⟩ := stamp_after_remove log sub val
  by_cases early : e ∈ b
  · have prev := stamp_barrier log sub val bar early
    have tied := log.replay_tied (c := c) hc (bar.sub.trans sub)
    refine .inl ⟨Option.ne_none_iff_exists'.mp (mt (tied.none_iff x).mpr (by simp [prev])),?_⟩
    intro r hr del
    have lt := y.net.dag.ranked (after _ hr del)
    by_contra out
    exact lt.asymm (y.net.dag.ranked (bar.prior r hr out early))
  rcases born b (bar.past cl (mem_sdiff.mpr ⟨here,early⟩)) with ⟨mem,h⟩|⟨ha,no,add,h⟩
  · exact .inl ⟨mem,fun r hr del ↦ h _ (after _ hr del) del⟩
  · exact .inr ⟨ha,mem_sdiff.mpr ⟨cl _ here ha,no⟩,add,fun r hr del ↦ h _ (after _ hr del) del⟩

end Proofs.BeeKEM.Security.Live.Roster

namespace Proofs.BeeKEM.Security.Proximity
open Finset
variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {x u : U}
    {t : Tree U P} {xs : List Nat} {keep clip : Nat → Bool} {a d : Nat} {M : Finset U}
theorem duplicates_drop (order : xs.SortedLT)
    (drop : ∀ j ∈ xs, clip j = false → Duplicate N t xs j) :
    Batch.pass t ((xs.filter clip).map N.msg) = Batch.pass t (xs.map N.msg) := by
  induction xs generalizing t with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp order.pairwise
    have h := ih (List.sortedLT_iff_pairwise.mpr rest)
      (t := Batch.applyOne t (N.msg j))
      (fun k hk no ↦ (drop k (List.mem_cons_of_mem _ hk) no).tail (lt _ hk) lt)
    rw [List.filter_cons]
    split
    · exact h
    rename_i no
    change Batch.pass t _ = Batch.pass (Batch.applyOne t (N.msg j)) _
    have eq := (drop j List.mem_cons_self (Bool.eq_false_iff.mpr no)).no_effect lt
    rw [eq] at h ⊢
    exact h

theorem filtered_birth (ready : Ready u t) (sorted : xs.SortedLT)
    (fixed : ∀ j ∈ xs, Fixed u (N.msg j))
    (past : (t.Member x ∧ ∀ k ∈ xs, keep k = true → ¬ (N.msg k).Removes x) ∨
      (a ∈ xs ∧ keep a = true ∧ (N.msg a).Adds x ∧
        ∀ k ∈ xs, keep k = true → (N.msg k).Removes x → k < a))
    (skip : ∀ j ∈ xs, keep j = false →
      ¬ (N.msg j).Removes x ∧ (j < a → Skippable N M xs j ∨ Duplicate N t xs j))
    (near : Together u x d (Batch.pass t ((xs.filter keep).map N.msg))) :
    Shared M u x d (Batch.pass t (xs.map N.msg)) := by
  classical
  let clip := fun j ↦ decide (j ≤ a ∨ ¬ (N.msg j).Adds x)
  have drop (j) (_hj : j ∈ xs.filter keep) (no : clip j = false) :
      Duplicate N t (xs.filter keep) j := by
    have neg := of_decide_eq_false no
    have add := Classical.byContradiction (fun h ↦ neg (.inr h))
    refine ⟨x,add,?_⟩
    rcases past with ⟨mem,gone⟩|⟨ha,yes,put,gone⟩
    · left
      exact ⟨mem, fun k hk _ ↦ gone _ (List.mem_filter.mp hk).1 (List.mem_filter.mp hk).2⟩
    · right
      refine ⟨a,List.mem_filter.mpr ⟨ha,yes⟩,lt_of_not_ge (fun ge ↦ neg (.inl ge)),put,?_⟩
      intro k hk lt _ rem
      exact lt.asymm (gone _ (List.mem_filter.mp hk).1 (List.mem_filter.mp hk).2 rem)
  rw [← duplicates_drop (List.sortedLT_iff_pairwise.mpr (sorted.pairwise.filter _)) drop,
    List.filter_filter] at near
  refine filtered_duplicates (keep := fun j ↦ clip j && keep j) ready sorted fixed ?_ near
  intro j hj no
  by_cases below : j < a
  · have kept : clip j = true := decide_eq_true (.inl below.le)
    have h := skip _ hj (by simpa [kept] using no)
    exact (h.2 below).imp_left (fun sk ↦ ⟨h.1,fun _ _ _ _ _ ↦ sk⟩)
  left
  constructor
  · by_cases yes : keep j = true
    · have gone : clip j = false := by simpa [yes] using no
      exact (drop j (List.mem_filter.mpr ⟨hj,yes⟩) gone).stays x
    · exact (skip _ hj (Bool.eq_false_iff.mpr yes)).1
  · intro k _ lt kept add
    exact (below (lt.trans_le ((of_decide_eq_true (Bool.and_eq_true _ _ |>.mp kept).1).resolve_right
      (not_not.mpr add)))).elim

variable {K : Keys P} {ops : Nat → Action U P} {all s v : View}
    {i : Nat} {ys : List Nat} {p : P.PK}
theorem birth_prefix {M : Finset U} (honest : N.Honest K ops all) (sub : s ⊆ all) (closed : N.dag.Closed s)
    (eq : (N.dag.batch s).sort = xs ++ i :: ys)
    (only : ∀ j ∈ xs, Fixed u (N.msg j))
    (birth : Barrier N.dag (N.dag.prior s) (N.dag.past i) →
      (((N.materialize (N.dag.prior s)).Member x ∧
        ∀ r ∈ N.dag.past i, (N.msg r).Removes x → r ∈ N.dag.prior s) ∨
       (a ∈ N.dag.past i \ N.dag.prior s ∧ (N.msg a).Adds x ∧
        ∀ r ∈ N.dag.past i, (N.msg r).Removes x → r ∈ N.dag.past a)))
    (skip : ∀ j ∈ xs, j ∉ N.dag.past i →
      ¬ (N.msg j).Removes x ∧ (j < a → Skippable N M xs j ∨
        Duplicate N (N.materialize (N.dag.prior s)) xs j))
    (live : (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)).key u ≠ none)
    (near : Together u x d (N.materialize (N.dag.past i))) :
    Shared M u x d (Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)) := by
  obtain ⟨hi,sorted,before⟩ := sorted_prefix eq
  have mem := N.dag.batch_sub s hi
  have past := closed i mem
  have bar := (Barrier.split_of_nonempty N.dag (show s.Nonempty from ⟨_,mem⟩)).past closed
    (i := i) (by rwa [prior_diff_batch])
  let v := N.dag.past i \ N.dag.prior s
  let b := N.materialize (N.dag.prior s)
  have inc (j) (hj : j ∈ v) : j ∈ xs := by
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hj
    exact (before _).mpr ⟨by rw [← prior_diff_batch]; exact Finset.mem_sdiff.mpr ⟨past hp,out⟩,
      N.dag.ranked hp⟩
  have single (z) (hz : z ∈ xs.map N.msg) : Fixed u z := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact only j hj
  have base : b.key u ≠ none := mt (stay single).mpr live
  have tracked := compare_history honest (past.trans sub) bar base
    (fun j hj ↦ only j (inc j hj)) d
  let keep := fun j ↦ decide (j ∈ N.dag.past i)
  have filt : v.sort = xs.filter keep := by
    apply List.SortedLT.eq_of_mem_iff v.sortedLT_sort
    · exact List.sortedLT_iff_pairwise.mpr (sorted.pairwise.filter _)
    intro j
    simp only [keep,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    refine ⟨fun h ↦ ⟨inc _ h,(Finset.mem_sdiff.mp h).1⟩,?_⟩
    rintro ⟨hj,hp⟩
    have hb := ((before _).mp hj).1
    rw [← prior_diff_batch] at hb
    exact Finset.mem_sdiff.mpr ⟨hp,(Finset.mem_sdiff.mp hb).2⟩
  have ready := ready_at honest (bar.sub.trans (past.trans sub)) base
  refine filtered_birth (keep := keep) (a := a) ready sorted only ?_
    (fun j hj no ↦ skip _ hj (of_decide_eq_false no)) ?_
  · rcases birth bar with ⟨mem,gone⟩|⟨ha,put,gone⟩
    · left
      refine ⟨mem,?_⟩
      intro k hk yes del
      have hb := ((before _).mp hk).1
      rw [← prior_diff_batch] at hb
      exact (mem_sdiff.mp hb).2 (gone _ (of_decide_eq_true yes) del)
    · right
      exact ⟨inc _ ha,decide_eq_true (mem_sdiff.mp ha).1,put,
        fun k _ yes del ↦ N.dag.ranked (gone _ (of_decide_eq_true yes) del)⟩
  rw [← filt]
  have one (z) (hz : z ∈ v.sort.map N.msg) : Fixed u z := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact only _ (inc j ((Finset.mem_sort _).mp hj))
  change (layout u d (Batch.pass b (v.sort.map N.msg)) x).near
  rw [(ready.pass one d).2]
  exact (tracked.2 x).near near

theorem transfer_positive (honest : N.Honest K ops all) (bound : v ⊆ all) (use : Patch P → Prop)
    (birth : ∀ i ∈ v, (N.materialize (N.dag.past i)).key x = some p →
      ∀ b, Barrier N.dag b (N.dag.past i) →
      (((N.materialize b).Member x ∧ ∀ r ∈ N.dag.past i, (N.msg r).Removes x → r ∈ b) ∨
       (a ∈ N.dag.past i \ b ∧ (N.msg a).Adds x ∧
        ∀ r ∈ N.dag.past i, (N.msg r).Removes x → r ∈ N.dag.past a)))
    (vis :
  ∀ i ∈ v, Loss N v i → ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).key x = some p →
    use m →
    ∀ j ∈ v, j < i → Fixed u (N.msg j) →
      (∃ s ⊆ v, N.dag.Closed s ∧ N.dag.Fork s ∧ i ∈ N.dag.batch s ∧ j ∈ N.dag.batch s ∧
        Changed N (N.dag.batch s) i j) → ((N.msg j).Removes x ∨ j < a) →
      j ∈ N.dag.past i) :
  ∀ s ⊆ v, N.dag.Closed s → N.dag.Fork s →
    ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys →
    ∀ u m ds, N.msg i = .update u m ds →
    u ∉ addedUsers (N.payload s) →
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    t.key u ≠ none → (N.materialize (N.dag.atEvent i)).key x = some p →
    use m →
    ∀ d, Together u x d (N.materialize (N.dag.past i)) →
      Shared (addedUsers (N.payload s)) u x d t := by
  intro s sub closed fork xs i ys eq u m ds sent old t live leaf last d near
  by_cases same : u = x
  · subst x
    exact (self_near live _).shared
  rw [Network.at_event,sent,Message.apply,Tree.key_install,ite_eq_right
    (fun h ↦ same h.1.symm)] at leaf
  obtain ⟨hi,_,before⟩ := sorted_prefix eq
  have notAdded : u ∉ addedUsers (xs.map N.msg) := by
    intro mem
    refine old (addedUsers_mono ?_ mem)
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact N.mem_payload.mpr ⟨j,((before j).mp hj).1,rfl⟩
  have change (j) (hj : j ∈ xs) : Fixed u (N.msg j) := by
    have inList := List.mem_map_of_mem (f := N.msg) hj
    exact ⟨fun add ↦ notAdded (mem_addedUsers.mpr ⟨_,inList,add⟩),
      fun rem ↦ live (pass_removed_absent _ (mem_removedUsers.mpr ⟨_,inList,rem⟩) notAdded)⟩
  refine birth_prefix (a := a) honest (sub.trans bound) closed eq change
    (birth i (sub (N.dag.batch_sub s hi)) leaf _) ?_ live near
  intro j hj no
  obtain ⟨hb,lt⟩ := (before j).mp hj
  have visible (loss : Loss N v i) (ch : Changed N (N.dag.batch s) i j) :=
    vis i (sub (N.dag.batch_sub s hi)) loss u m ds sent same
      leaf last j (sub (N.dag.batch_sub s hb)) lt (change j hj) ⟨s,sub,closed,fork,hi,hb,ch⟩
  have lost (y) (rem : (N.msg j).Removes y) : Loss N v i :=
    ⟨s,sub,closed,hi,j,hb,lt,no,.inl ⟨y,rem⟩⟩
  refine ⟨fun rem ↦ no (visible (lost _ rem) (.inl ⟨_,rem⟩) (.inl rem)),?_⟩
  intro ja
  by_cases duplicate : Duplicate N (N.materialize (N.dag.prior s)) xs j
  · exact .inr duplicate
  left
  have safe (loss : Loss N v i) : ¬ Changed N (N.dag.batch s) i j := fun ch ↦
    no (visible loss ch (.inr ja))
  cases msg : N.msg j with
  | update => exact .inl (by rw [Network.isUpdate,msg])
  | remove y =>
    have rem : (N.msg j).Removes y := by rw [msg]; exact rfl
    exact (safe (lost _ rem) (.inl ⟨y,rem⟩)).elim
  | add y p =>
    have hit : (N.msg j).Adds y := by rw [msg]; exact rfl
    refine .inr ⟨y,p,msg,mem_addedUsers.mpr ⟨_,N.mem_payload.mpr ⟨j,hb,rfl⟩,hit⟩,?_⟩
    intro l hl jl rem
    obtain ⟨inB,li⟩ := (before l).mp hl
    exact safe (loss_add sub closed eq hj no duplicate hit hl jl rem)
      (.inr ⟨l,inB,jl,li,y,hit,rem⟩)

end Proofs.BeeKEM.Security.Proximity

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {hh : 0 < h} {x : Draw P m q h} {b u : User m} {τ : Tape P}
    {c j l d e : Nat} {i : Slot q} {p r : P.PK} {a : Coord m q}

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "rootKey" => τ.key (Tree.depth (v.net.materialize (v.net.dag.past (i.val+1))))
local notation "netPath" => Security.Route (broadcasts v.net v.seen)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (sent : v.ops (i.val+1) = .update u τ)
include log alloc inj

theorem stamp_of_current {s : View} (he : e ∈ v.seen)
    (rot : (v.net.msg e).Rotates b) (fresh : (v.net.msg e).fresh = some (b,p))
    (sub : s ⊆ v.seen) (leaf : (v.net.materialize s).key b = some p) :
    Roster.replay t.dag t.log e s b = some (e+1) := by
  obtain ⟨idx,issued,key,label⟩ := (log.replay_tied he sub).label leaf
  have issued' := issued_subset v.net b sub issued
  have used : e+1 ∈ v.net.issued v.seen b := issued_succ_iff.mpr ⟨he,.inr rot⟩
  have first := alloc.leaf b idx p issued' key
  have second := alloc.leaf b (e+1) p used (by simp [Network.personal,fresh])
  have same := (alloc.bound.injective hh (used_of_issued issued') (used_of_issued used)
    (inj (first.symm.trans second))).2
  have up : v.net.isUpdate e = true := by
    cases he : v.net.msg e <;> simp [Network.isUpdate,he,Message.Rotates] at rot ⊢
  rw [Archive.entry,ite_eq_left up] at same
  rw [Archive.entry_some same] at label
  exact label

include mem sent
theorem missing_birth (he : e ∈ v.seen)
    (rot : (v.net.msg e).Rotates b) (fresh : (v.net.msg e).fresh = some (b,p))
    (start : Begins v.net v.seen b p r) (route : (netPath) r (rootKey))
    {f : Nat} (hf : f ∈ (view)) (next : (v.net.msg f).Rotates b) (lt : e < f) :
    ∃ a, (a = 0 ∨ a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b) ∧
      ∃ j ∈ (view), e ∈ v.net.dag.past j ∧ f ∉ v.net.dag.atEvent j ∧
        (v.net.materialize (v.net.dag.past j)).key b = some p ∧
        (∃ z ∈ (v.net.msg j).versions, (netPath) r z.pk ∧ (netPath) z.pk (rootKey)) ∧
        ∃ s ⊆ (view), v.net.dag.Closed s ∧ v.net.dag.Fork s ∧ j ∈ v.net.dag.batch s ∧
          ∃ o ∈ v.net.dag.batch s, o < j ∧ o ∉ v.net.dag.past j ∧
            Proximity.Changed v.net (v.net.dag.batch s) j o ∧
            ((v.net.msg o).Removes b ∨
              (o < a ∧ a ∈ v.net.dag.batch s ∧ e ∈ v.net.dag.batch s ∧
                a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b ∧
                ∀ k ∈ v.net.dag.past j, (v.net.msg k).Removes b → k ∈ v.net.dag.past a)) := by
  have sub := v.net.dag.event_subset v.closed mem
  have aligned : Roster.Aligned v v.net.dag t.log := by rw [log.graph]; exact log
  have val (s) (sub' : s ⊆ v.seen) (leaf : (v.net.materialize s).key b = some p) :
      Roster.replay v.net.dag t.log e s b = some (e+1) := by
    rw [log.graph]
    exact stamp_of_current log alloc inj he rot fresh sub' leaf
  obtain ⟨a,tag,birth⟩ := Roster.positive_birth aligned he he rot
  refine ⟨a,tag,?_⟩
  by_contra off
  have need : (tree).key b ≠ some p := by
    intro leaf
    exact lt.not_ge (Nat.le_of_succ_le_succ
      (aligned.replay_latest e sub _ _ (val _ sub leaf) f hf next))
  have own : HasPersonal v.net v.seen b p :=
    ⟨e+1,issued_succ_iff.mpr ⟨he,.inr rot⟩,by simp [Network.personal,fresh]⟩
  apply need
  suffices Proximity.CarriesVia v.net v.seen b p r (rootKey) (view) from
    this.current v.honest (separated_keys alloc inj) (causal_keys alloc inj)
      v.closed mem sent rfl start own route
  refine Proximity.transfer_positive (a := a) v.honest sub
    (fun m ↦ ∃ z ∈ m.layers, (netPath) r z.pk ∧ (netPath) z.pk (rootKey)) ?_ ?_
  · intro j hj leaf B bar
    have bound := v.closed _ (sub hj)
    exact (birth _ bound (v.net.dag.past_closed _) (val _ bound leaf) B bar).imp_right And.right
  intro j hj _ w path ds up ne leaf used o _ oj _ same aff
  by_contra no
  obtain ⟨z,hz,first,last⟩ := used
  obtain ⟨s,ss,cl,fork,bj,bo,ch⟩ := same
  have bound := v.closed _ (sub hj)
  have src := val _ bound leaf
  have inc := (Roster.stamp_after_remove aligned bound src).1
  have out : f ∉ v.net.dag.atEvent j := by
    intro hit
    rcases mem_insert.mp hit with eq|prior
    · rw [eq,up,Message.Rotates] at next
      exact ne next.symm
    · exact lt.not_ge (Nat.le_of_succ_le_succ (aligned.replay_latest e bound _ _ src f prior next))
  apply off
  refine ⟨j,hj,inc,out,leaf,⟨z,by rwa [up,Message.versions],first,last⟩,
    s,ss,cl,fork,bj,o,bo,oj,no,ch,aff.imp_right ?_⟩
  intro before
  obtain ⟨seen,put⟩ := tag.resolve_left (fun eq ↦ before.not_ge (eq.le.trans (Nat.zero_le _)))
  have hb : a ∈ v.net.dag.batch s := mem_filter.mpr
    ⟨cl _ (cl _ (v.net.dag.batch_sub _ bj) inc) seen,(mem_filter.mp bo).2.trans before.le⟩
  have eb : e ∈ v.net.dag.batch s := mem_filter.mpr
    ⟨cl _ (v.net.dag.batch_sub _ bj) inc,(mem_filter.mp hb).2.trans (v.net.dag.ranked seen).le⟩
  refine ⟨before,hb,eb,seen,put,?_⟩
  intro k hk del
  exact by
    have tmp := birth _ bound (v.net.dag.past_closed _) src ∅
      ⟨empty_subset _,fun _ _ _ ↦ empty_subset _⟩
    rcases tmp with old|h
    · exact (notMem_empty k (old.2 k hk del)).elim
    exact h.2.2.2 k hk del

open Timing
theorem returned_positive (he : e ∈ (view))
    (rot : (v.net.msg e).Rotates b) (fresh : (v.net.msg e).fresh = some (b,p))
    (start : Begins v.net v.seen b p r) (route : (netPath) r (rootKey))
    {k cut : Nat} {A B : List (Query (User m))} {L : View}
    (entry : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (point : Checkpoint t.log (i.val+1))
    (leak : AtLeak t.dag t.log b L A B cut) (seen : e ∈ L)
    (small : Scan.issuedAfter t.log L b e < k) :
    ∃ f ∈ (view), nextRotation b B = some f ∧ (v.net.msg f).Rotates b ∧
      e < cut ∧ cut ≤ f ∧ L ⊆ v.net.dag.past f ∧ L ⊆ v.net.dag.past (i.val+1) ∧
      ∃ a, (a = 0 ∨ a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b) ∧
        ∃ j ∈ (view), e ∈ v.net.dag.past j ∧ f ∉ v.net.dag.atEvent j ∧
          (v.net.materialize (v.net.dag.past j)).key b = some p ∧
          (∃ z ∈ (v.net.msg j).versions, (netPath) r z.pk ∧ (netPath) z.pk (rootKey)) ∧
          ∃ s ⊆ (view), v.net.dag.Closed s ∧ v.net.dag.Fork s ∧ j ∈ v.net.dag.batch s ∧
            ∃ o ∈ v.net.dag.batch s, o < j ∧ o ∉ v.net.dag.past j ∧
              Proximity.Changed v.net (v.net.dag.batch s) j o ∧
              ((v.net.msg o).Removes b ∨
                (o < a ∧ a ∈ v.net.dag.batch s ∧ e ∈ v.net.dag.batch s ∧
                  a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b ∧
                  ∀ k ∈ v.net.dag.past j, (v.net.msg k).Removes b → k ∈ v.net.dag.past a)) := by
  have sub := v.net.dag.event_subset v.closed mem
  have up := (log.rotate_iff (sub he)).mpr rot
  have restore : Restored t.dag t.log b L (i.val+1) := by
    by_contra off
    exact small.not_ge (covered_row entry safe leak.leak seen up point (log.graph ▸ he) off)
  have whole := (leak.restored_view restore).2
  obtain ⟨f,first,prior⟩ := restore
  have recovered := firstRecovery_spec first
  obtain ⟨after,before⟩ := leak.recovery_view recovered
  rw [← log.graph] at prior whole before
  have turn := (log.rotate_iff (sub prior)).mp recovered.2.1
  have ec := leak.inside e seen
  exact ⟨f,prior,leak.first_eq.symm.trans first,turn,ec,after,before,whole,
    missing_birth log mem alloc inj sent (sub he) rot fresh start route prior turn (ec.trans_le after)⟩

omit log alloc inj mem sent in
theorem recovery_invitation {f o : Nat} (hf : f ∈ v.seen) (turn : (v.net.msg f).Rotates b)
    (seen : o ∈ v.net.dag.past f) (gone : (v.net.msg o).Removes b)
    (no : o ∉ v.net.dag.past j) :
    ∃ a ∈ v.net.dag.past f, (v.net.msg a).Adds b ∧ o ∈ v.net.dag.past a ∧
      a ∉ v.net.dag.past j ∧
      ∀ k ∈ v.net.dag.past f, (v.net.msg k).Removes b → k ∈ v.net.dag.past a := by
  have live : (v.net.materialize (v.net.dag.past f)).Member b := by
    obtain ⟨ok,msg⟩ := v.honest f hf
    rw [msg] at turn
    cases act : v.ops f <;> simp only [act,Action.send,Message.Rotates] at turn
    subst b
    rw [act] at ok
    exact ok
  obtain ⟨a,ha,inv,after⟩ := Roster.active_after_removals (v.closed _ hf) live ⟨o,seen,gone⟩
  have before := after o seen gone
  exact ⟨a,ha,inv,before,fun h ↦ no (v.net.dag.trans h before),after⟩

open Timing
theorem returned_positive_band (he : e ∈ (view))
    (rot : (v.net.msg e).Rotates b) (fresh : (v.net.msg e).fresh = some (b,p))
    (start : Begins v.net v.seen b p r) (route : (netPath) r (rootKey))
    {k cut : Nat} {A B : List (Query (User m))} {L : View}
    (entry : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (point : Checkpoint t.log (i.val+1))
    (leak : AtLeak t.dag t.log b L A B cut) (seen : e ∈ L)
    (small : Scan.issuedAfter t.log L b e < k) :
    ∃ f ∈ (view), nextRotation b B = some f ∧ (v.net.msg f).Rotates b ∧
      e < cut ∧ cut ≤ f ∧ L ⊆ v.net.dag.past f ∧ L ⊆ v.net.dag.past (i.val+1) ∧
      ∃ a, (a = 0 ∨ a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b) ∧
        ∃ j ∈ (view), e ∈ v.net.dag.past j ∧ f ∉ v.net.dag.atEvent j ∧
          (v.net.materialize (v.net.dag.past j)).key b = some p ∧
          (∃ z ∈ (v.net.msg j).versions, (netPath) r z.pk ∧ (netPath) z.pk (rootKey)) ∧
          ∃ s, Barrier v.net.dag s (view) ∧ v.net.dag.Closed s ∧ v.net.dag.Fork s ∧ j ∈ v.net.dag.batch s ∧
            ∃ o ∈ v.net.dag.batch s, o < j ∧ o ∉ v.net.dag.past j ∧
              Proximity.Changed v.net (v.net.dag.batch s) j o ∧
              (f ∈ v.net.dag.batch s ∨ s ⊆ v.net.dag.past f) ∧
            (((v.net.msg o).Removes b ∧ ¬ (v.net.materialize s).Member b ∧
              (f ∈ v.net.dag.batch s ∨ ∃ w ∈ v.net.dag.past f, (v.net.msg w).Adds b ∧
                s ⊆ v.net.dag.past w)) ∨
                (o < a ∧ a ∈ v.net.dag.batch s ∧ e ∈ v.net.dag.batch s ∧
                  a ∈ v.net.dag.past e ∧ (v.net.msg a).Adds b ∧
                  ∀ k ∈ v.net.dag.past j, (v.net.msg k).Removes b → k ∈ v.net.dag.past a)) := by
  obtain ⟨f,hf,nf,turn,ec,cf,lf,li,a,tag,j,hj,ej,fj,leaf,via,S,sub,_,_,jS,o,oS,oj,no,ch,res⟩ :=
    returned_positive log mem alloc inj sent he rot fresh start route entry safe point leak seen small
  have cl := v.net.dag.event_closed (i.val+1)
  have all := v.net.dag.event_subset v.closed mem
  obtain ⟨s,bar,bj⟩ := Proximity.Bands.locate v.net.dag hj
  have inB : v.net.dag.batch S ⊆ v.net.dag.batch s :=
    fun _ ha ↦ Proximity.Bands.companion bar bj ⟨S,sub,ha,jS⟩
  have bo := inB oS
  have fork : v.net.dag.Fork s := by
    refine ⟨⟨j,v.net.dag.batch_sub _ bj⟩,?_⟩
    intro l _ eq
    rw [eq,DAG.batch_event,mem_singleton] at bj bo
    exact oj.ne (bo.trans bj.symm)
  have order : f ∈ v.net.dag.batch s ∨ s ⊆ v.net.dag.past f := by
    by_cases fs : f ∈ s
    · left
      rw [← prior_diff_batch]
      exact mem_sdiff.mpr ⟨fs,fun old ↦ fj (mem_insert_of_mem (v.net.dag.before_batch old bj))⟩
    · exact .inr (bar.prior f hf fs)
  refine ⟨f,hf,nf,turn,ec,cf,lf,li,a,tag,j,hj,ej,fj,leaf,via,s,bar,
    Proximity.Bands.closed bar cl,fork,bj,o,bo,oj,no,ch.mono inB,order,?_⟩
  rcases res with rem|⟨oa,ba,be,rest⟩
  · have absent : ¬ (v.net.materialize s).Member b :=
      fun active ↦ ((Network.fork_membership fork _).mp active).2 ⟨o,bo,rem⟩
    refine .inl ⟨rem,absent,?_⟩
    rcases order with same|later
    · exact .inl same
    right
    have live : (v.net.materialize (v.net.dag.past f)).Member b := by
      obtain ⟨ok,msg⟩ := v.honest f (all hf)
      rw [msg] at turn
      cases act : v.ops f <;> simp only [act,Action.send,Message.Rotates] at turn
      subst b
      rw [act] at ok
      exact ok
    have cut' := bar.restrict later (cl _ hf)
    rcases Roster.birth_barrier (v.closed _ (all hf)) live with old|⟨w,hw,add,_,atCut⟩
    · exact (absent (old s cut').1).elim
    exact ⟨w,hw,add,bar.prior _ (cl _ hf hw) (fun h ↦ absent (atCut s cut' h).1)⟩
  exact .inr ⟨oa,inB ba,inB be,rest⟩

end TracePlan
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels

namespace Proofs.BeeKEM.Security.Live.Roster
open Finset
variable {U : Type} [DecidableEq U] {P : Suite} {qs : List (Query U)}
  {y : Sample U P} {s : View} {c a : Nat} {x : U}

theorem add_no_rotation (add : (y.net.msg a).Adds x) :
    ¬ (y.net.msg a).Rotates x := by
  cases msg : y.net.msg a <;> simp [msg, Message.Adds, Message.Rotates] at add ⊢

/-- The invitation which actually set the surviving stamp started from an inactive leaf.
No earlier invitation for this member occurred in its batch. -/
theorem effective_batch (log : Aligned y y.net.dag qs) (hc : c ∈ y.seen) (sub : s ⊆ y.seen)
    (tag : replay y.net.dag qs c s x = some (a+1)) (add : (y.net.msg a).Adds x)
    (hit : a ∈ y.net.dag.batch s) :
    ¬ (y.net.materialize (y.net.dag.prior s)).Member x ∧
    (∀ i ∈ y.net.dag.batch s, i < a → ¬ (y.net.msg i).Adds x) ∧
    (∀ i ∈ y.net.dag.batch s, ¬ (y.net.msg i).Removes x) := by
  have ha := y.net.dag.batch_sub _ hit
  have hs : s.Nonempty := ⟨a,ha⟩
  have prior := (y.net.dag.prior_lt hs).1.trans sub
  have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
    fun _ hi ↦ sub (y.net.dag.batch_sub s ((mem_sort _).mp hi))
  rw [replay,dite_eq_left hs] at tag
  simp only [batch] at tag
  split at tag
  · contradiction
  rename_i keep
  have off (i) (hi : i ∈ y.net.dag.batch s) (rem : (y.net.msg i).Removes x) : False :=
    keep ((log.removed _ part x).mpr (Batch.out_iff.mpr
      ⟨_,List.mem_map_of_mem (f := y.net.msg) ((mem_sort _).mpr hi),rem⟩))
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (show a ∈ (y.net.dag.batch s).sort from (mem_sort _).mpr hit)
  obtain ⟨_,_,before⟩ := sorted_prefix eq
  have px : ∀ i ∈ xs, i ∈ y.seen := fun i hi ↦ sub (y.net.dag.batch_sub _ ((before i).mp hi).1)
  have py : ∀ i ∈ ys, i ∈ y.seen := by
    intro i hi
    apply part
    rw [eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)
  have dist := (y.net.dag.batch s).sortedLT_sort.pairwise
  rw [eq,List.pairwise_append,List.pairwise_cons] at dist
  rw [eq,pass,List.foldl_append,List.foldl_cons] at tag
  let v := replay y.net.dag qs c (y.net.dag.prior s)
  let w := pass qs v xs
  have atA : push qs w a x = some (a+1) :=
    (pass_prev log py tag).resolve_left (fun h ↦ lt_irrefl a (dist.2.1.1 a h))
  have missing : w x = none := by
    cases h : w x with
    | none => rfl
    | some n =>
      have still := log.retain (sub ha) h (add_no_rotation add) (by simp [atA])
      have old : w x = some (a+1) := h.trans (still.symm.trans atA)
      rcases pass_prev log px old with hx|hb
      · exact (lt_irrefl a ((before _).mp hx).2).elim
      exact (y.net.dag.not_past a (y.net.dag.before_batch
        (stamp_after_remove log prior hb).1 hit)).elim
  have tied := (log.replay_tied hc prior).pass log xs px
  have none := (tied.none_iff x).mp missing
  have no (m) (hm : m ∈ xs.map y.net.msg) : ¬ m.Removes x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact off i ((before _).mp hi).1
  have absent : ¬ (Batch.pass (y.net.materialize (y.net.dag.prior s)) (xs.map y.net.msg)).Member x := by
    rintro ⟨p,hp⟩
    rw [none] at hp
    contradiction
  rw [Batch.pass_member no] at absent
  refine ⟨fun h ↦ absent (.inl h), ?_, off⟩
  exact fun i hi lt inv ↦ absent (.inr ⟨_,List.mem_map_of_mem (f := y.net.msg)
    ((before i).mpr ⟨hi,lt⟩),inv⟩)

theorem active_before_rotation {f : Nat} (hf : f ∈ y.seen) (rot : (y.net.msg f).Rotates x) :
    (y.net.materialize (y.net.dag.past f)).Member x := by
  obtain ⟨ok,msg⟩ := y.honest f hf
  rw [msg] at rot
  cases act : y.ops f <;> simp only [act,Action.send,Message.Rotates] at rot
  subst x
  rw [act] at ok
  exact ok

/-- An effective invitation places *all* rotations and removals in a common,
inactive barrier strictly before that invitation. -/
theorem initial_stamp_order (log : Aligned y y.net.dag qs) (hc : c ∈ y.seen)
    (sub : s ⊆ y.seen) (closed : y.net.dag.Closed s)
    (tag : replay y.net.dag qs c s x = some (a+1)) (add : (y.net.msg a).Adds x) :
    ∃ b, Barrier y.net.dag b s ∧ b ⊆ y.net.dag.past a ∧ ¬ (y.net.materialize b).Member x ∧
      (∀ o ∈ s, (y.net.msg o).Removes x → o ∈ b) ∧
      (∀ f ∈ s, (y.net.msg f).Rotates x → f ∈ b) := by
  obtain ⟨ha,after⟩ := stamp_after_remove log sub tag
  obtain ⟨t,bar,hit⟩ := Proximity.Bands.locate y.net.dag ha
  have ha' := y.net.dag.batch_sub t hit
  have bl := Barrier.split_of_nonempty y.net.dag (show t.Nonempty from ⟨a,ha'⟩)
  have big := Proximity.Bands.compose bl bar
  obtain ⟨absent,first,off⟩ := effective_batch log hc (bar.sub.trans sub)
    (stamp_barrier log sub tag bar ha') add hit
  refine ⟨_,big,fun _ hi ↦ y.net.dag.before_batch hi hit,absent,?_,?_⟩
  · intro o ho rem
    have inside := Proximity.Bands.earlier bar ha' ho (y.net.dag.ranked (after o ho rem)).le
    rw [← y.net.dag.partition t] at inside
    exact (mem_union.mp inside).resolve_right (fun h ↦ off _ h rem)
  intro f hf rot
  have fa : f < a := by
    have le := log.replay_latest c sub _ _ tag f hf rot
    have ne : f ≠ a := by rintro rfl; exact add_no_rotation add rot
    omega
  by_contra out
  have bf := big.past closed (mem_sdiff.mpr ⟨hf,out⟩)
  have live := active_before_rotation (sub hf) rot
  rcases birth_barrier (y.closed f (sub hf)) live with old|⟨w,hw,inv,_,atCut⟩
  · exact absent (old _ bf).1
  have before := (y.net.dag.ranked hw).trans fa
  have inside := Proximity.Bands.earlier bar ha' (closed _ hf hw) before.le
  apply first w _ before inv
  rw [← prior_diff_batch]
  exact mem_sdiff.mpr ⟨inside,fun h ↦ absent (atCut _ bf h).1⟩
end Proofs.BeeKEM.Security.Live.Roster

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Finset Origin Timing
variable {P : Suite} {m q h : Nat}
    {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {hh : 0 < h} {x : Draw P m q h} {b u : User m} {τ : Tape P}
    {c j f : Nat} {i : Slot q} {s : View} {r : P.PK}

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "rootKey" => τ.key (Tree.depth (v.net.materialize (v.net.dag.past (i.val+1))))
local notation "netPath" => Security.Route (broadcasts v.net v.seen)
local notation "firstKey" => table x (init b)

variable (log : Roster.Aligned v t.dag t.log)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (mem : i.val+1 ∈ v.seen) (sent : v.ops (i.val+1) = .update u τ)
include log alloc inj

theorem initial_after_rotation (sub : s ⊆ v.seen) (cl : v.net.dag.Closed s)
    (hf : f ∈ s) (turn : (v.net.msg f).Rotates b)
    (leaf : (v.net.materialize s).key b = some (firstKey)) :
    ∃ a ∈ s, (v.net.msg a).Adds b ∧
      ∃ B, Barrier v.net.dag B s ∧ B ⊆ v.net.dag.past a ∧ ¬ (v.net.materialize B).Member b ∧
        (∀ o ∈ s, (v.net.msg o).Removes b → o ∈ B) ∧
        (∀ e ∈ s, (v.net.msg e).Rotates b → e ∈ B) := by
  have aligned : Roster.Aligned v v.net.dag t.log := by rw [log.graph]; exact log
  obtain ⟨idx,issued,key,label⟩ := (aligned.replay_tied (sub hf) sub).label leaf
  have same := inj (alloc.leaf b idx _ (issued_subset v.net b sub issued) key)
  have initial : Archive.entry v.net idx = none := by
    cases eq : Archive.entry v.net idx <;> simp [eq,personal,init,focus] at same ⊢
  have lt := aligned.replay_latest f sub _ _ label f hf turn
  cases idx with
  | zero => omega
  | succ a =>
    obtain ⟨ha,add|rot⟩ := issued_succ_iff.mp issued
    · exact ⟨a,ha,add,Roster.initial_stamp_order aligned (sub hf) sub cl label add⟩
    · cases eq : v.net.msg a <;>
        simp [eq,Message.Rotates,Archive.entry,Network.isUpdate] at rot initial

omit alloc inj in
theorem frontier_before_last {k d o : Nat} {L : View}
    (entry : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (pair : SplitPair t.dag t.log d b L o)
    (small : Scan.later t.log L b (Scan.lastAdd t.log L b) < k) :
    Scan.lastAdd t.log L b ∈ L ∧
    (v.net.msg (Scan.lastAdd t.log L b)).Adds b ∧
    k ≤ Scan.later t.log L b (Scan.lastAdd t.log L b) +
      ((splitRows t.dag t.log d b o).filter (· < Scan.lastAdd t.log L b)).card := by
  let a := Scan.lastAdd t.log L b
  let rows := splitRows t.dag t.log d b o
  have before (j) (hj : j ∈ rows) : j ∈ L ∧ Query.update b j ∈ t.log := by
    obtain ⟨inside,up,_⟩ := mem_splitRows.mp hj
    exact ⟨t.dag.event_subset (entry.closed b L pair.leaked) (ctou_seen pair.frontier).1 inside,up⟩
  have bound : k ≤ Scan.later t.log L b a + (rows.filter (· ≤ a)).card := by
    rw [Scan.later_eq]
    apply (pair.bound safe).trans
    have sub : rows ⊆ (Security.rotations t.log L b).filter (a < ·) ∪ rows.filter (· ≤ a) := by
      intro j hj
      exact mem_union.mpr ((lt_or_ge a j).imp
        (fun lt ↦ mem_filter.mpr ⟨mem_rotations.mpr (before j hj),lt⟩)
        (fun le ↦ mem_filter.mpr ⟨hj,le⟩))
    exact (card_le_card sub).trans (card_union_le ..)
  have pos : 0 < (rows.filter (· ≤ a)).card := by
    change Scan.later t.log L b a < k at small
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨mem,le⟩ := mem_filter.mp hj
  have positive := (entry.positive b L pair.leaked j (before j mem).1).trans_le le
  have active : (Scan.added t.log L b).Nonempty := by
    by_contra none
    have zero : a = 0 := by
      rw [show a = Scan.lastAdd t.log L b by rfl, Scan.lastAdd,
        not_nonempty_iff_eq_empty.mp none,sup_empty]
      rfl
    exact positive.ne' zero
  have last : a ∈ Scan.added t.log L b := by
    simpa [a,Scan.lastAdd] using (sup_mem_of_nonempty (f := id) active)
  obtain ⟨inL,inv⟩ := Scan.mem_added.mp last
  obtain ⟨u,add⟩ := inv
  have seen := ((log.records _ positive _).mp (Roster.add_log.mpr add)).1
  have join := (log.add_iff seen).mp ⟨u,add⟩
  refine ⟨inL,join,bound.trans (Nat.add_le_add_left (card_le_card ?_) _)⟩
  intro r hr
  obtain ⟨inRows,lt⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨inRows,lt.lt_of_ne ?_⟩
  rintro rfl
  exact Roster.add_no_rotation join ((log.rotate_iff seen).mp (before _ inRows).2)

omit alloc inj in
theorem initial_receipt {k d cut : Nat} {A Z : List (Query (User m))} {L : View}
    (entry : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (point : Checkpoint t.log d) (leak : AtLeak t.dag t.log b L A Z cut)
    (small : Scan.later t.log L b (Scan.lastAdd t.log L b) < k) :
    (¬ ∃ o ∈ L, IsUpdate t.log o) ∨
    (∃ f ∈ v.net.dag.atEvent d, nextRotation b Z = some f ∧ (v.net.msg f).Rotates b ∧
      cut ≤ f ∧ L ⊆ v.net.dag.past f ∧ L ⊆ v.net.dag.past d) ∨
    ((∃ o, SplitPair t.dag t.log d b L o) ∧
      Scan.lastAdd t.log L b ∈ L ∧ (v.net.msg (Scan.lastAdd t.log L b)).Adds b ∧
      ∀ o, SplitPair t.dag t.log d b L o →
        k ≤ Scan.later t.log L b (Scan.lastAdd t.log L b) +
          ((splitRows t.dag t.log d b o).filter (· < Scan.lastAdd t.log L b)).card) := by
  by_cases seen : ∃ o ∈ L, IsUpdate t.log o
  · right
    by_cases early : Early t.dag t.log d L
    · left
      have restore : Restored t.dag t.log b L d := early.first entry safe point leak.leak seen
      have all := (leak.restored_view restore).2
      obtain ⟨f,first,prior⟩ := restore
      have recovered := firstRecovery_spec first
      obtain ⟨after,before⟩ := leak.recovery_view recovered
      have pos : 0 < f := (entry.toActual.event point.2.1 point.2.2).pos f prior
      have used := ((log.records _ pos _).mp (Roster.update_log.mpr recovered.2.1)).1
      rw [← log.graph] at prior all before
      exact ⟨f,prior,leak.first_eq.symm.trans first,(log.rotate_iff used).mp recovered.2.1,after,before,all⟩
    right
    unfold Early at early
    push Not at early
    obtain ⟨j,hj,up,out⟩ := early
    obtain ⟨o,ho,link⟩ := ctou_covers (g := t.dag) hj up
    have pair : SplitPair t.dag t.log d b L o :=
      ⟨point.1,leak.leak,ho,fun old ↦ out (before_of_at_before link old)⟩
    obtain ⟨ha,add,_⟩ := frontier_before_last log entry safe pair small
    exact ⟨⟨o,pair⟩,ha,add,fun _ each ↦ (frontier_before_last log entry safe each small).2.2⟩
  exact .inl seen
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
