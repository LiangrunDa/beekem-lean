module

public import Proofs.BeeKEM.Security.GeneralTimingPublished
public import Proofs.BeeKEM.Security.GeneralWalletLog
public import Proofs.BeeKEM.Security.SelectLevelsFoldBandLocate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow

open Finset Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {v : BeeKEM.Sample U P}
  {s t b : View} {x : U} {a r o d : Nat}

theorem step (sub : s ⊆ v.seen) (hs : s.Nonempty) :
    (v.net.materialize s).Member x ↔
      ((v.net.materialize (v.net.dag.prior s)).Member x ∨
        ∃ i ∈ v.net.dag.batch s, (v.net.msg i).Adds x) ∧
      ¬ ∃ i ∈ v.net.dag.batch s, (v.net.msg i).Removes x := by
  by_cases event : ∃ i ∈ s, s = v.net.dag.atEvent i
  · obtain ⟨i,hi,rfl⟩ := event
    obtain ⟨valid,sent⟩ := v.honest i (sub hi)
    rw [Network.at_event,DAG.prior_event,DAG.batch_event]
    have eq : (Batch.applyOne (v.net.materialize (v.net.dag.past i))
        (v.net.msg i)).Member x ↔
        ((v.net.msg i).apply (v.net.materialize (v.net.dag.past i))).Member x := by
      rw [sent,Tree.Member,Tree.Member,Action.one_eq valid]
    rw [← eq,Batch.one_member]
    simp
  exact Network.fork_membership ⟨hs,fun i hi h ↦ event ⟨i,hi,h⟩⟩ x

theorem after_cut (sub : s ⊆ v.seen) (bar : Barrier v.net.dag b s)
    (clean : ∀ i ∈ s, (v.net.msg i).Removes x → i ∈ b) :
    (v.net.materialize s).Member x ↔ (v.net.materialize b).Member x ∨
      ∃ j ∈ s, j ∉ b ∧ (v.net.msg j).Adds x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · subst s
      exact ⟨fun h ↦ .inl h,fun h ↦ h.resolve_right (fun ⟨_,hi,out,_⟩ ↦ out hi)⟩
    have ne := Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))
    have hs := ne.mono Finset.sdiff_subset
    have lt := v.net.dag.prior_lt hs
    have prev := ih _ lt (lt.1.trans sub) (bar.restrict (bar.le_prior eq) lt.1)
      (fun i hi ↦ clean _ (lt.1 hi))
    have later (i) (hi : i ∈ v.net.dag.batch s) := mem_sdiff.mp (bar.batch_sub eq hi)
    rw [step sub hs,prev]
    constructor
    · rintro ⟨(old | ⟨j,hj,add⟩),_⟩
      · exact old.imp_right fun ⟨i,hi,rest⟩ ↦ ⟨i,lt.1 hi,rest⟩
      exact .inr ⟨j,(later j hj).1,(later j hj).2,add⟩
    · refine fun h ↦ ⟨?_,fun ⟨i,hi,rem⟩ ↦ (later _ hi).2 (clean i (later _ hi).1 rem)⟩
      rcases h with old|⟨j,hj,out,add⟩
      · exact .inl (.inl old)
      rw [← v.net.dag.partition s] at hj
      exact (mem_union.mp hj).imp (fun early ↦ .inr ⟨j,early,out,add⟩)
        (fun late ↦ ⟨j,late,add⟩)

theorem invite_absent (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x) :
    ¬ (v.net.materialize (v.net.dag.past a)).Member x := by
  obtain ⟨enabled,sent⟩ := v.honest a ha
  rw [sent] at add
  cases act : v.ops a <;> simp [act,Action.send,Message.Adds] at add
  subst x
  rw [act] at enabled
  rintro ⟨p,h⟩
  rw [enabled.2] at h
  contradiction

theorem rotate_live (hr : r ∈ v.seen) (rot : (v.net.msg r).Rotates x) :
    (v.net.materialize (v.net.dag.past r)).Member x := by
  obtain ⟨enabled,sent⟩ := v.honest r hr
  rw [sent] at rot
  cases act : v.ops r <;> simp [act,Action.send,Message.Rotates] at rot
  subst x
  rw [act] at enabled
  exact enabled

theorem before_last (sub : s ⊆ v.seen) (live : (v.net.materialize s).Member x)
    (ha : a ∈ s) (last : ∀ j ∈ s, (v.net.msg j).Adds x → j ≤ a) :
    ∃ b, Barrier v.net.dag b s ∧ a ∉ b ∧ ∀ i ∈ s, (v.net.msg i).Removes x → i ∈ b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := ⟨_,ha⟩
    obtain ⟨prev,no⟩ := (step sub hs).mp live
    have cut := Barrier.split_of_nonempty v.net.dag hs
    have early (i) (hi : i ∈ s) (rem : (v.net.msg i).Removes x) :
        i ∈ v.net.dag.prior s := by
      rw [← v.net.dag.partition s] at hi
      exact (mem_union.mp hi).resolve_right fun late ↦ no ⟨i,late,rem⟩
    by_cases old : a ∈ v.net.dag.prior s
    · have kept := prev.resolve_right (fun ⟨j,hj,add⟩ ↦
        (v.net.dag.ranked (v.net.dag.before_batch old hj)).not_ge
          (last _ (v.net.dag.batch_sub s hj) add))
      have lt := v.net.dag.prior_lt hs
      obtain ⟨b,bar,out,rest⟩ := ih _ lt (lt.1.trans sub) kept old
        (fun j hj ↦ last _ (lt.1 hj))
      exact ⟨b,Bands.compose bar cut,out,fun i hi del ↦ rest _ (early _ hi del) del⟩
    exact ⟨_,cut,old,early⟩

theorem project (sub : s ⊆ v.seen)
    (live : (v.net.materialize s).Member x)
    (ha : a ∈ s) (add : (v.net.msg a).Adds x)
    (last : ∀ j ∈ s, (v.net.msg j).Adds x → j ≤ a) :
    (∀ o ∈ s, (v.net.msg o).Removes x → o ∈ v.net.dag.past a) ∧
      ∀ t ⊆ s, v.net.dag.Closed t → a ∈ t → (v.net.materialize t).Member x := by
  obtain ⟨b,bar,out,old⟩ := before_last sub live ha last
  have bp := bar.prior a ha out
  refine ⟨fun o ho rem ↦ bp (old o ho rem),?_⟩
  intro t ts closed atA
  exact (after_cut (ts.trans sub) (bar.restrict (bp.trans (closed a atA)) ts)
    (fun i hi ↦ old _ (ts hi))).mpr (.inr ⟨a,atA,out,add⟩)

theorem other_invitation (sub : s ⊆ v.seen) (cl : v.net.dag.Closed s)
    (live : (v.net.materialize s).Member x)
    (ha : a ∈ s) (add : (v.net.msg a).Adds x)
    (last : ∀ j ∈ s, (v.net.msg j).Adds x → j ≤ a)
    (hr : r ∈ s) (turn : (v.net.msg r).Rotates x) (lt : r < a)
    (miss : r ∉ v.net.dag.past a) :
    ∃ e ∈ v.net.dag.past r, (v.net.msg e).Adds x ∧ Concurrent v.net.dag e a := by
  obtain ⟨b,bar,out,old⟩ := before_last sub live ha last
  have ar := bar.past cl (mem_sdiff.mpr ⟨ha,out⟩)
  have absent := invite_absent (sub ha) add
  have none := mt (after_cut (x := x) ((cl a ha).trans sub) ar
    (fun i hi ↦ old _ (cl _ ha hi))).mpr absent
  have rOut : r ∉ b := fun hb ↦ miss (ar.sub hb)
  have br := bar.past cl (mem_sdiff.mpr ⟨hr,rOut⟩)
  have available := rotate_live (sub hr) turn
  obtain ⟨e,er,eb,new⟩ := ((after_cut ((cl r hr).trans sub) br
    (fun i hi ↦ old _ (cl _ hr hi))).mp available).resolve_left
      (fun h ↦ none (.inl h))
  have ea := (v.net.dag.ranked er).trans lt
  exact ⟨e,er,new,ea.ne,fun h ↦ none (.inr ⟨_,h,eb,new⟩),
    fun h ↦ ea.not_ge (v.net.dag.ranked h).le⟩

theorem receive_removal (cl : v.net.dag.Closed s) (fresh : d ∉ s)
    (sub : s ∪ v.net.dag.atEvent d ⊆ v.seen)
    (live : (v.net.materialize (s ∪ v.net.dag.atEvent d)).Member x)
    (ho : o ∈ s ∪ v.net.dag.atEvent d) (new : o ∉ s)
    (rem : (v.net.msg o).Removes x) : s ⊆ v.net.dag.past d := by
  let L := s ∪ v.net.dag.atEvent d
  have hd : d ∈ L := mem_union_right _ (mem_insert_self ..)
  have hs : L.Nonempty := ⟨_,hd⟩
  have batch : d ∈ v.net.dag.batch L := by
    rw [← prior_diff_batch]
    refine mem_sdiff.mpr ⟨hd,?_⟩
    intro early
    have cut := v.net.dag.cut_mem hs
    obtain ⟨j,hj⟩ : ∃ j, j ∈ v.net.dag.batch L :=
      ⟨_,mem_filter.mpr ⟨(mem_filter.mp cut).1,le_rfl⟩⟩
    have dj := v.net.dag.before_batch early hj
    rcases mem_union.mp (v.net.dag.batch_sub L hj) with js|prior
    · exact fresh (cl _ js dj)
    exact v.net.dag.not_past d (before_of_before_at dj prior)
  have no := ((step sub hs).mp live).2
  have early : o ∈ v.net.dag.prior L := by
    by_contra late
    exact no ⟨o,by rw [← prior_diff_batch]; exact mem_sdiff.mpr ⟨ho,late⟩,rem⟩
  intro i hi
  by_contra miss
  have later : i ∈ v.net.dag.batch L := by
    rw [← prior_diff_batch]
    exact mem_sdiff.mpr ⟨mem_union_left _ hi,fun h ↦ miss (v.net.dag.before_batch h batch)⟩
  exact new (cl i hi (v.net.dag.before_batch early later))

section

variable {m c k cut : Nat} {w : BeeKEM.Sample (User m) P} {u : User m}
  {qs front back : List (Query (User m))}

theorem late_old
    (log : Roster.Aligned w w.net.dag qs) (sub : s ⊆ w.seen)
    (entry : EntryLog w.net.dag qs) (safe : BeePred w.net.dag k qs)
    (point : Checkpoint qs c)
    (leak : AtLeak w.net.dag qs u s front back cut)
    (published : c < cut) (seen : ∃ o ∈ s, IsUpdate qs o)
    (small : Scan.later qs s u (Scan.lastAdd qs s u) < k)
    (live : (w.net.materialize s).Member u)
    (old : Scan.lastAdd qs s u ∈ w.net.dag.atEvent c) :
    ∃ a ∈ s, a = Scan.lastAdd qs s u ∧ (w.net.msg a).Adds u ∧
      ∃ r ∈ s, (w.net.msg r).Rotates u ∧ r < a ∧ r ∉ w.net.dag.atEvent c ∧
        ∃ e ∈ w.net.dag.past r, (w.net.msg e).Adds u ∧ Concurrent w.net.dag e a := by
  have conflict : ¬ JoinsBefore w.net.dag qs c s u :=
    fun h ↦ small.not_ge (leak.published_initial entry safe point published seen h)
  unfold JoinsBefore at conflict
  push Not at conflict
  obtain ⟨r,hr,up,miss,j,hj,y,add,le⟩ := conflict
  let a := Scan.lastAdd qs s u
  have hj' : j ∈ Scan.added qs s u := Scan.mem_added.mpr ⟨hj,y,add⟩
  have ne : (Scan.added qs s u).Nonempty := ⟨_,hj'⟩
  have mem : a ∈ Scan.added qs s u := by
    have eq : a = (Scan.added qs s u).max' ne :=
      le_antisymm (Finset.sup_le fun t ht ↦ Finset.le_max' _ t ht)
        (Finset.le_sup (f := id) (Finset.max'_mem _ _))
    rw [eq]
    exact Finset.max'_mem _ _
  obtain ⟨ha,inv⟩ := Scan.mem_added.mp mem
  have invite := (log.add_iff (sub ha)).mp inv
  have bound (i) (hi : i ∈ s) (new : (w.net.msg i).Adds u) : i ≤ a :=
    Finset.le_sup (f := id) (Scan.mem_added.mpr ⟨hi,(log.add_iff (sub hi)).mpr new⟩)
  have lt : r < a := lt_of_le_of_ne (le.trans (Finset.le_sup (f := id) hj'))
    (fun eq ↦ miss (by rw [eq]; exact old))
  have off : r ∉ w.net.dag.past a :=
    fun h ↦ miss (mem_insert_of_mem (before_of_before_at h old))
  have rot := (log.rotate_iff (sub hr)).mp up
  exact ⟨a,ha,rfl,invite,r,hr,rot,lt,miss,
    other_invitation sub (entry.closed _ _ leak.leak) live ha invite bound hr rot lt off⟩

end

#print axioms late_old

theorem project_all (sub : s ⊆ v.seen) (live : (v.net.materialize s).Member x)
    (inc : t ⊆ s) (closed : v.net.dag.Closed t)
    (keep : ∀ i ∈ s, (v.net.msg i).Adds x → i ∈ t) :
    (v.net.materialize t).Member x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : t = s
    · exact eq.symm ▸ live
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ t from fun h ↦ eq (Finset.Subset.antisymm inc h))).mono Finset.sdiff_subset
    obtain ⟨prev,no⟩ := (step sub hs).mp live
    have lt := v.net.dag.prior_lt hs
    have cut := Barrier.split_of_nonempty v.net.dag hs
    by_cases before : t ⊆ v.net.dag.prior s
    · have inOld := prev.resolve_right fun ⟨j,hj,add⟩ ↦
        (v.net.dag.not_past j (v.net.dag.before_batch
          (before (keep _ (v.net.dag.batch_sub s hj) add)) hj))
      exact ih _ lt (lt.1.trans sub) inOld before (fun _ h ↦ keep _ (lt.1 h))
    obtain ⟨i,hi,out⟩ := Finset.not_subset.mp before
    have pre := (cut.prior i (inc hi) out).trans (closed _ hi)
    refine (after_cut (inc.trans sub) (cut.restrict pre inc) ?_).mpr ?_
    · intro i hi del
      by_contra outside
      exact no ⟨i,by rw [← prior_diff_batch]; exact mem_sdiff.mpr ⟨inc hi,outside⟩,del⟩
    · exact prev.imp_right fun ⟨j,hj,add⟩ ↦ ⟨j,keep _ (v.net.dag.batch_sub s hj) add,
        fun h ↦ v.net.dag.not_past j (v.net.dag.before_batch h hj),add⟩

def Move (N : Network U P) (all : View) (x : U) (s t : View) : Prop :=
  s ⊆ all ∧ N.dag.Closed s ∧ ∃ d ∈ all, d ∉ s ∧ t = s ∪ N.dag.atEvent d ∧
    (N.materialize t).Member x ∧ (N.dag.past d ⊆ s ∨ (N.msg d).Adds x ∧
      ∀ i ∈ N.dag.past d, (N.materialize (N.dag.atEvent i)).Member x → i ∈ s)

abbrev Route (N : Network U P) (all : View) (x : U) :=
  Relation.ReflTransGen (Move N all x)

variable {N : Network U P} {all p : View}

theorem Move.inc (mv : Move N all x s t) : s ⊆ t := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := mv
  exact subset_union_left

theorem route_inc (rte : Route N all x s t) : s ⊆ t := by
  induction rte with
  | refl => exact Finset.Subset.refl _
  | tail _ mv ih => exact ih.trans mv.inc

theorem route_member (rte : Route N all x ∅ t) (ht : t.Nonempty) :
    (N.materialize t).Member x := by
  cases rte with
  | refl => exact (ht.ne_empty rfl).elim
  | tail _ mv =>
    obtain ⟨_,_,_,_,_,_,live,_⟩ := mv
    exact live

theorem restrict_move (mv : Move v.net v.seen x s t) (cl : v.net.dag.Closed p)
    (keep : ∀ i ∈ t, (v.net.msg i).Adds x → i ∈ p) :
    Route v.net p x (s ∩ p) (t ∩ p) := by
  obtain ⟨sub,closed,d,issued,fresh,rfl,live,valid⟩ := mv
  by_cases dOld : d ∈ p
  · have old := v.net.dag.event_subset cl dOld
    have subset := Finset.union_subset sub (v.net.dag.event_subset v.closed issued)
    have post : v.net.dag.Closed ((s ∪ v.net.dag.atEvent d) ∩ p) := by
      intro i hi j hj
      obtain ⟨ht,hp⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨(mem_union.mp ht).imp
        (fun h ↦ closed _ h hj) (fun h ↦ v.net.dag.event_closed _ _ h hj) |>.elim
          (mem_union_left _) (mem_union_right _), cl i hp hj⟩
    refine Relation.ReflTransGen.single ⟨inter_subset_right,?_,d,dOld,
      fun h ↦ fresh (mem_inter.mp h).1,?_,project_all subset live inter_subset_left post
        (fun i hi add ↦ mem_inter.mpr ⟨hi, keep _ hi add⟩),?_⟩
    · exact fun i hi j hj ↦ mem_inter.mpr ⟨closed _ (mem_inter.mp hi).1 hj,
        cl _ (mem_inter.mp hi).2 hj⟩
    · rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr old]
    exact valid.imp (fun h ↦ subset_inter h (cl _ dOld))
      (fun ⟨add,ok⟩ ↦ ⟨add,fun i hi mem ↦ mem_inter.mpr ⟨ok _ hi mem,cl _ dOld hi⟩⟩)
  · have past := valid.resolve_right fun h ↦ dOld
      (keep d (mem_union_right _ (mem_insert_self ..)) h.1)
    have eq : (s ∪ v.net.dag.atEvent d) ∩ p = s ∩ p := by
      ext i
      simp only [mem_inter,mem_union,DAG.atEvent,mem_insert]
      exact ⟨fun ⟨h,k⟩ ↦ ⟨h.elim id (fun q ↦ q.elim
        (fun hd ↦ (dOld (hd ▸ k)).elim) (fun hi ↦ past hi)),k⟩,fun ⟨h,k⟩ ↦ ⟨.inl h,k⟩⟩
    rw [eq]

theorem restrict_route (rte : Route v.net v.seen x s t) (cl : v.net.dag.Closed p)
    (keep : ∀ i ∈ t, (v.net.msg i).Adds x → i ∈ p) :
    Route v.net p x (s ∩ p) (t ∩ p) := by
  induction rte with
  | refl => exact .refl
  | tail _ mv ih =>
    exact (ih (fun i hi ↦ keep _ (mv.inc hi))).trans (restrict_move mv cl keep)

variable {M : Network U P} {remaining : View}

theorem Move.transport (mv : Move N all x s t) (closed : N.dag.Closed all)
    (equal : Unchanged N M all) (incl : all ⊆ remaining) :
    Move M remaining x s t := by
  obtain ⟨sub,cl,d,hd,new,rfl,live,valid⟩ := mv
  have ev (i) (hi : i ∈ all) : M.dag.atEvent i = N.dag.atEvent i := by
    rw [DAG.atEvent,DAG.atEvent,equal.past i hi]
  refine ⟨sub.trans incl,equal.closed cl sub,d,incl hd,new,
    by rw [ev _ hd],?_,?_⟩
  · rw [(equal.restrict (union_subset sub (N.dag.event_subset closed hd))).materialize]
    exact live
  · rw [equal.past d hd,equal.msg d hd]
    refine valid.imp_right (fun ⟨add,ok⟩ ↦ ⟨add,?_⟩)
    intro i hi mem
    have present := closed d hd hi
    rw [ev i present,(equal.restrict (N.dag.event_subset closed present)).materialize] at mem
    exact ok i hi mem

theorem route_transport (rte : Route N all x s t) (closed : N.dag.Closed all)
    (equal : Unchanged N M all) (incl : all ⊆ remaining) :
    Route M remaining x s t := by
  induction rte with
  | refl => exact .refl
  | tail _ mv ih => exact ih.tail (mv.transport closed equal incl)

theorem route_extends {w : BeeKEM.Sample U P} (rte : Route v.net v.seen x s t)
    (ext : Extends v w) : Route w.net w.seen x s t := by
  induction rte with
  | refl => exact .refl
  | tail _ mv ih =>
    have ne : v.seen.Nonempty := by
      obtain ⟨_,_,i,hi,_⟩ := mv
      exact ⟨_,hi⟩
    exact ih.tail (mv.transport v.closed (ext.unchanged ne) fun i hi ↦ (ext.retained i hi).1)

theorem frozen {w : BeeKEM.Sample U P} (ext : Extends v w) (s0 : s ⊆ v.seen)
    (rte : Route w.net w.seen x s t)
    (keep : ∀ i ∈ t, (w.net.msg i).Adds x → i ∈ v.seen) :
    Route v.net v.seen x s (t ∩ v.seen) := by
  by_cases ne : v.seen.Nonempty
  · have same := ext.unchanged ne
    have closed := same.closed v.closed (Finset.Subset.refl _)
    have back : Unchanged w.net v.net v.seen :=
      ⟨same.creator.symm,same.initial.symm,fun i hi ↦ (same.past i hi).symm,
        fun i hi ↦ (same.msg i hi).symm⟩
    have short := restrict_route rte closed keep
    rw [inter_eq_left.mpr s0] at short
    exact route_transport short closed back (Finset.Subset.refl _)
  · have eq := Finset.not_nonempty_iff_eq_empty.mp ne
    rw [eq] at s0 ⊢
    rw [subset_empty.mp s0,inter_empty]

theorem published {g : Group U P} {a : Action U P} (x : U)
    (ok : a.Enabled (g.tree a.author)) (noSelf : ¬ a.Removes a.author) :
    let y := g.publish a ok
    Route y.whole.net y.whole.seen x (g.inbox x) (y.inbox x) := by
  intro y
  by_cases same : x = a.author
  · subst x
    have mem : (g.tree a.author).Member a.author := by
      cases a with
      | add | remove => exact ok.1
      | update => exact ok
    have live : (y.tree a.author).Member a.author := by
      rw [show y = _ from rfl,g.publish_tree]
      exact (Action.membership ok a.author).mpr ⟨.inl mem,noSelf⟩
    refine Relation.ReflTransGen.single ⟨(g.sub _).trans (subset_insert _ _),
      (g.unchanged a).closed (g.closed _) (g.sub _),g.rank,mem_insert_self ..,
      fun h ↦ g.fresh (g.sub _ h),?_,live,.inl ?_⟩
    · change g.advance a a.author = _ ∪ (g.network a).dag.atEvent g.rank
      simp [Group.advance,DAG.atEvent]
    change (g.network a).dag.past g.rank ⊆ _
    rw [g.past_new]
  · change Route _ _ _ _ (g.advance a x)
    rw [Group.advance,ite_eq_right same]

theorem delivered {g : Group U P} {u : U} (x : U) (hi : d ∈ g.whole.seen)
    (ok : g.ready u d = true) :
    Route g.whole.net g.whole.seen x (g.inbox x) ((g.receive u d hi).inbox x) := by
  by_cases same : x = u
  · subst x
    obtain ⟨new,live,valid⟩ := (g.ready_iff u d).mp ok
    rw [g.inbox_receive]
    exact Relation.ReflTransGen.single ⟨g.sub _,g.closed _,d,hi,new,rfl,live,
      valid.imp_right (g.invited_iff u d).mp⟩
  · change Route _ _ _ _ (g.merge u d x)
    rw [Group.merge,ite_eq_right same]

section

open SingleChallenge IdealSecret Archive

variable {Ω : Type} {n : Nat} (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool)

theorem transition (st : State U Ω P) (req : Request U) (x : U) :
    let next := (D.transition k st req).answer.state
    Route (D.sample next).net (D.sample next).seen x (st.inbox x) (next.inbox x) := by
  rcases st with ⟨seed,_ | g⟩
  · cases req with
    | create u xs => cases xs <;> exact .refl
    | _ => exact .refl
  cases req with
  | add | remove | update =>
    simp only [Data.transition,Data.issue]
    split
    · rename_i perm
      exact published x ((g.permitted_iff _).mp perm).1 ((g.permitted_iff _).mp perm).2
    exact .refl
  | deliver =>
    simp only [Data.transition,Data.deliver]
    split
    · exact .refl
    · rename_i i idx
      split
      · rename_i ok
        exact delivered x (Group.index_sound idx).1 ok
      exact .refl
  | create u xs => cases xs <;> exact .refl
  | _ => exact .refl

theorem call (st : Machine U Ω P) (req : Request U) (b : Option Bool) (x : U) :
    let next := (D.controller.source.game.call k ω st req b).state.1.1
    Route (D.sample next).net (D.sample next).seen x (st.1.1.inbox x) (next.inbox x) := by
  have here := transition D k st.1.1 req x
  cases req <;> rcases b with _ | (_ | _) <;> exact here

theorem to_leak (j : Nat) (st : Machine U Ω P) (a : Strategy U (Response U P n))
    (leak : Query.compromise x s ∈ (D.controller.source.game.execute k ω w j st a).log) :
    let y := D.sample (D.controller.source.game.finish k ω w j st a).1.1
    Route y.net y.seen x (st.1.1.inbox x) s := by
  induction a generalizing st j with
  | stop => contradiction
  | ask req next ih =>
    let ans := answerAt D k ω w j st req
    rcases List.mem_cons.mp leak with now | later
    · rw [(compromise_result D k ω w j st now).2]
    have tail := ih ans.reply (j+req.cost) ans.state later
    have first := call D k ω st req (if req.cost = 0 then none else some (w j)) x
    have ext := D.finish_progress k ω w (j+req.cost) ans.state (next ans.reply)
    exact (route_extends first ext.extendsSample).trans tail

theorem actual_route (A : Game.Player U (Response U P n))
    (leak : Query.compromise x s ∈ (D.controller.source.game.run A k w ω).log) :
    let y := D.controller.final A k w ω
    Route y.net y.seen x ∅ s :=
  to_leak D k ω w 0 (D.controller.source.game.init k ω).1
    (A (D.controller.source.game.init k ω).2) leak

theorem actual_member (A : Game.Player U (Response U P n))
    (leak : Query.compromise x s ∈ (D.controller.source.game.run A k w ω).log)
    (hs : s.Nonempty) :
    ((D.controller.final A k w ω).net.materialize s).Member x :=
  route_member (actual_route D k ω w A leak) hs

theorem frozen_to_leak (j : Nat) (st : Machine U Ω P) (a : Strategy U (Response U P n))
    (leak : Query.compromise x s ∈ (D.controller.source.game.execute k ω w j st a).log)
    (keep : ∀ i ∈ s,
      ((D.sample (D.controller.source.game.finish k ω w j st a).1.1).net.msg i).Adds x →
      i ∈ (D.sample st.1.1).seen) :
    let v := D.sample st.1.1
    Route v.net v.seen x (st.1.1.inbox x) (s ∩ v.seen) :=
  frozen (D.finish_progress k ω w j st a).extendsSample (Archive.inbox D st.1.1 x).1
    (to_leak D k ω w j st a leak) keep

end

theorem route_sub (rte : Route N all x ∅ t) (cl : N.dag.Closed all) : t ⊆ all := by
  cases rte with
  | refl => exact empty_subset _
  | tail _ mv =>
    obtain ⟨sub,_,d,hd,_,rfl,_⟩ := mv
    exact union_subset sub (N.dag.event_subset cl hd)

section

open SingleChallenge IdealSecret Archive

variable {Ω : Type} {m n : Nat} (D : Data (User m) Ω P n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Game.Player (User m) (Response (User m) P n))
    (f : Transform Ω n)

theorem derived_route :
    let t := (D.derived f).game.run A k w ω
    let y := D.derivedFinal f A k w ω
    ∀ u s, Query.compromise u s ∈ t.log → Route y.net y.seen u ∅ s := by
  rw [Data.adapt_run,Data.adapt_final]
  exact fun u s leak ↦ actual_route D k ω w _ leak

theorem derived_late_old :
    let t := (D.derived f).game.run A k w ω
    ∀ u s c front back, t.log = front ++ Query.compromise u s :: back →
      BeePred t.dag k t.log → Checkpoint t.log c → IsUpdate front c →
      (∃ o ∈ s, IsUpdate t.log o) → Scan.later t.log s u (Scan.lastAdd t.log s u) < k →
      Scan.lastAdd t.log s u ∈ t.dag.atEvent c →
      ∃ a ∈ s, a = Scan.lastAdd t.log s u ∧ (∃ b, Query.add b u a ∈ t.log) ∧
        ∃ r ∈ s, Query.update u r ∈ front ∧ r < a ∧ r ∉ t.dag.atEvent c ∧
          ∃ e ∈ t.dag.past r, (∃ b, Query.add b u e ∈ t.log) ∧ Concurrent t.dag e a := by
  intro t u s c front back split safe point pub seen small old
  let y := D.derivedFinal f A k w ω
  obtain ⟨cut,moment⟩ := D.timeline_derived k ω w f A front u s back split
  have leak : AtLeak t.dag t.log u s front back cut := ⟨moment,split⟩
  have log : Roster.Aligned y t.dag t.log := Roster.aligned_derived D k ω w A f
  have entry : EntryLog t.dag t.log := entries_derived D k ω w A f
  have rte : Route y.net y.seen u ∅ s := derived_route D k ω w A f u s leak.leak
  have active := route_member rte (seen.imp fun _ h ↦ h.1)
  have sub := route_sub rte y.closed
  have eq := log.graph
  rw [← eq] at log entry safe leak old ⊢
  obtain ⟨a,ha,eqA,add,r,hr,rot,lt,miss,e,er,other,co⟩ :=
    late_old log sub entry safe point leak (leak.prior_update point pub) seen small active old
  exact ⟨a,ha,eqA,(log.add_iff (sub ha)).mpr add,r,hr,
    (leak.sent_iff (log.positive r (sub hr)) ((log.rotate_iff (sub hr)).mpr rot)).mpr
      (leak.inside r hr),lt,miss,e,er,(log.add_iff (y.closed _ (sub hr) er)).mpr other,co⟩

end

theorem fill {s : View} (sub : t ⊆ all) (inc : s ⊆ t) (cs : N.dag.Closed s) (ct : N.dag.Closed t)
    (live : ∀ q, s ⊆ q → q ⊆ t → N.dag.Closed q → (N.materialize q).Member x) :
    Route N all x s t := by
  by_cases eq : s = t
  · rw [eq]
  have ne : (t \ s).Nonempty := sdiff_nonempty.mpr
    (fun h ↦ eq (Finset.Subset.antisymm inc h))
  let d := (t \ s).min' ne
  have hd : d ∈ t \ s := Finset.min'_mem _ _
  obtain ⟨dt,ds⟩ := mem_sdiff.mp hd
  have past : N.dag.past d ⊆ s := by
    intro i hi
    by_contra outside
    exact (N.dag.ranked hi).not_ge (Finset.min'_le _ _ (mem_sdiff.mpr ⟨ct d dt hi,outside⟩))
  have cl : N.dag.Closed (insert d s) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|old
    · exact past.trans (subset_insert _ _)
    exact (cs _ old).trans (subset_insert _ _)
  have remain := insert_subset dt inc
  apply Relation.ReflTransGen.head (b := insert d s)
  · exact ⟨inc.trans sub,cs,d,sub dt,ds,
      by rw [DAG.atEvent,union_insert,union_eq_left.mpr past],
      live _ (subset_insert _ _) remain cl,.inl past⟩
  exact fill (s := insert d s) sub remain cl ct fun q h ↦ live q ((subset_insert _ _).trans h)
termination_by (t \ s).card
decreasing_by
  refine card_lt_card ⟨sdiff_subset_sdiff (Finset.Subset.refl _) (subset_insert _ _),?_⟩
  exact fun back ↦ (mem_sdiff.mp (back hd)).2 (mem_insert_self ..)

theorem fill_crossed (sub : t ⊆ v.seen) (inc : s ⊆ t) (cs : v.net.dag.Closed s)
    (ct : v.net.dag.Closed t) (start : s.Nonempty → (v.net.materialize s).Member x)
    (live : (v.net.materialize t).Member x) (ha : a ∈ t)
    (last : ∀ j ∈ t, (v.net.msg j).Adds x → j ≤ a)
    (crossed : ¬ s ⊆ v.net.dag.past a) :
    Route v.net v.seen x s t := by
  obtain ⟨b,bar,out,old⟩ := before_last sub live ha last
  obtain ⟨i,hi,miss⟩ := not_subset.mp crossed
  have absent : i ∉ b := fun h ↦ miss (bar.prior _ ha out h)
  have bs := (bar.prior _ (inc hi) absent).trans (cs i hi)
  have hs := (after_cut (inc.trans sub) (bar.restrict bs inc) (fun j hj ↦ old _ (inc hj))).mp
    (start ⟨_,hi⟩)
  apply fill sub inc cs ct
  intro q sq qt _
  exact (after_cut (qt.trans sub) (bar.restrict (bs.trans sq) qt) (fun j hj ↦ old _ (qt hj))).mpr
    (hs.imp_right fun ⟨j,hj,added⟩ ↦ ⟨j,sq hj,added⟩)

theorem add_live (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x) :
    (v.net.materialize (v.net.dag.atEvent a)).Member x := by
  have sub := v.net.dag.event_subset v.closed ha
  rw [step sub ⟨a,mem_insert_self ..⟩,DAG.batch_event]
  refine ⟨.inr ⟨a,mem_singleton_self _,add⟩,?_⟩
  rintro ⟨j,hj,rem⟩
  obtain rfl := mem_singleton.mp hj
  cases eq : v.net.msg j <;> simp [eq,Message.Adds,Message.Removes] at add rem

theorem visible_before (sub : t ⊆ v.seen) (ct : v.net.dag.Closed t)
    (bar : Barrier v.net.dag b t) (old : ∀ i ∈ t, (v.net.msg i).Removes x → i ∈ b)
    (ha : a ∈ t) (out : a ∉ b) (add : (v.net.msg a).Adds x)
    (hr : r ∈ v.net.dag.past a)
    (active : (v.net.materialize (v.net.dag.atEvent r)).Member x) : r ∈ b := by
  by_contra outside
  have tr := v.net.dag.event_subset (v.net.dag.past_closed a) hr
  have small := tr.trans (ct _ ha)
  have rb := (bar.prior r (ct _ ha hr) outside).trans (subset_insert r _)
  have base := (after_cut (small.trans sub) (bar.restrict rb small)
    (fun j hj ↦ old j (small hj))).mp active
  exact invite_absent (sub ha) add
    ((after_cut ((ct _ ha).trans sub) (bar.past ct (mem_sdiff.mpr ⟨ha,out⟩))
      (fun j hj ↦ old j (ct _ ha hj))).mpr
        (base.imp_right fun ⟨j,hj,rest⟩ ↦ ⟨j,tr hj,rest⟩))

#print axioms fill_crossed
#print axioms visible_before

def needed (N : Network U P) (x : U) (s : View) (a : Nat) : View :=
  s ∪ ((N.dag.past a).filter fun i ↦
    ((N.materialize (N.dag.atEvent i)).key x).isSome).biUnion N.dag.atEvent

theorem mem_needed : r ∈ needed N x s a ↔ r ∈ s ∨
    ∃ i ∈ N.dag.past a, (N.materialize (N.dag.atEvent i)).Member x ∧ r ∈ N.dag.atEvent i := by
  simp [needed,Tree.Member,Option.isSome_iff_exists,and_assoc]

theorem needed_sub (before : s ⊆ N.dag.past a) : needed N x s a ⊆ N.dag.past a := by
  intro j hj
  rcases mem_needed.mp hj with old | ⟨i,hi,_,ji⟩
  · exact before old
  exact N.dag.event_subset (N.dag.past_closed a) hi ji

theorem needed_closed (cl : N.dag.Closed s) : N.dag.Closed (needed N x s a) := by
  intro i hi j hj
  rcases mem_needed.mp hi with old | ⟨r,hr,live,ir⟩
  · exact mem_needed.mpr (.inl (cl _ old hj))
  exact mem_needed.mpr (.inr ⟨r,hr,live,N.dag.event_closed _ _ ir hj⟩)

theorem first_outside (rte : Route N all x s t) (cl : N.dag.Closed p)
    (initial : s ⊆ p) (ends : ¬ t ⊆ p) :
    ∃ u, Route N all x s u ∧ u ⊆ p ∧ N.dag.Closed u ∧
      ∃ d ∈ t, d ∉ p ∧ ∀ i ∈ N.dag.past d,
        (N.materialize (N.dag.atEvent i)).Member x → i ∈ u := by
  induction rte with
  | refl => exact (ends initial).elim
  | @tail u t priorRoute mv ih =>
    by_cases inP : u ⊆ p
    · obtain ⟨_,closed,d,_,_,rfl,_,valid⟩ := mv
      refine ⟨u,priorRoute,inP,closed,d,mem_union_right _ (mem_insert_self ..),
        fun h ↦ ends (union_subset inP (N.dag.event_subset cl h)),?_⟩
      exact valid.elim (fun all _ hi _ ↦ all hi) And.right
    obtain ⟨z,r,pz,cz,d,hd,rest⟩ := ih inP
    exact ⟨z,r,pz,cz,d,mv.inc hd,rest⟩

theorem route_iff_needed (sub : t ⊆ v.seen) (cs : v.net.dag.Closed s)
    (ct : v.net.dag.Closed t) (live : (v.net.materialize t).Member x)
    (ha : a ∈ t) (add : (v.net.msg a).Adds x)
    (last : ∀ j ∈ t, (v.net.msg j).Adds x → j ≤ a) (before : s ⊆ v.net.dag.past a) :
    Route v.net v.seen x s t ↔ Route v.net v.seen x s (needed v.net x s a) := by
  let q := needed v.net x s a
  have clq : v.net.dag.Closed q := needed_closed cs
  have qa : q ⊆ v.net.dag.past a := needed_sub before
  have qs := qa.trans ((ct a ha).trans sub)
  constructor
  · intro rte
    obtain ⟨u,priorRoute,inside,clu,d,hd,out,req⟩ :=
      first_outside rte (v.net.dag.past_closed a) before (fun h ↦ v.net.dag.not_past a (h ha))
    obtain ⟨b,bar,late,old⟩ := before_last sub live ha last
    have bd := bar.prior _ hd (fun h ↦ out (bar.prior _ ha late h))
    have qu : q ⊆ u := by
      intro j hj
      rcases mem_needed.mp hj with init | ⟨i,hi,active,at_i⟩
      · exact route_inc priorRoute init
      have ib := visible_before sub ct bar old ha late add hi active
      exact v.net.dag.event_subset clu (req _ (bd ib) active) at_i
    have keep (j) (hj : j ∈ u) (inv : (v.net.msg j).Adds x) : j ∈ q :=
      mem_needed.mpr (.inr ⟨j,inside hj,add_live (sub (ct a ha (inside hj))) inv,mem_insert_self ..⟩)
    have rt := restrict_route priorRoute clq keep
    have sq : s ⊆ q := subset_union_left
    rw [inter_eq_left.mpr sq,inter_eq_right.mpr qu] at rt
    exact route_transport rt clq ⟨rfl,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩ qs
  · intro rte
    have recvA : Move v.net v.seen x q (v.net.dag.atEvent a) := by
      refine ⟨qs,clq,a,sub ha,fun h ↦ v.net.dag.not_past a (qa h),
        (union_eq_right.mpr (qa.trans (subset_insert _ _))).symm,add_live (sub ha) add,
        .inr ⟨add,?_⟩⟩
      exact fun j hj mem ↦ mem_needed.mpr (.inr ⟨j,hj,mem,mem_insert_self ..⟩)
    refine (rte.tail recvA).trans (fill sub (v.net.dag.event_subset ct ha)
      (v.net.dag.event_closed _) ct ?_)
    exact fun z za zt clz ↦ (project sub live ha add last).2 z zt clz (za (mem_insert_self ..))

#print axioms route_iff_needed
#print axioms derived_late_old
#print axioms actual_member
#print axioms frozen_to_leak
#print axioms frozen
#print axioms published
#print axioms delivered
#print axioms restrict_route
#print axioms project
#print axioms other_invitation
#print axioms receive_removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow
