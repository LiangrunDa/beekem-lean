module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanMissing
public import Proofs.BeeKEM.Security.SelectLevelsFoldBandLocate

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {K : Keys P} {ops : Nat → Action U P} {all s : View} {x u : U}
    {p q r : P.PK} {i j : Nat} {t l b : Tree U P} {τ : Tape P}

namespace ChosenPath

def Here (N : Network U P) (i : Nat) (r : P.PK) : Prop :=
  ∃ v ∈ (N.msg i).versions, v.pk = r

structure Exact (N : Network U P) (all : View) : Prop where
  same : ∀ {i j r}, i ∈ all → j ∈ all → Here N i r → Here N j r → i = j
  loop : ∀ {v : Version P} {r}, v ∈ broadcasts N all →
    Route (broadcasts N all) r v.pk → Route (broadcasts N all) v.pk r → v.pk = r

theorem absent (exactKeys : Exact N all) (cov : Covered (broadcasts N s) t)
    (sub : s ⊆ all) (free : ∀ i ∈ s, ¬ Here N i r) :
    Through N all x p r r t := by
  induction t with
  | node a b w ia ib =>
    refine ⟨ia cov.1, ib cov.2.1, ?_⟩
    intro v single _ f g
    obtain ⟨i, hi, hv⟩ := mem_broadcasts.mp (cov.2.2 v single).1
    exact (free i hi ⟨v,hv,exactKeys.loop (mem_broadcasts.mpr ⟨i,sub hi,hv⟩) f g⟩).elim
  | _ => trivial

theorem lookup (h : Through N all x p q q t)
    (idx : Indexed N all t) (sep : SeparatedKeys N ops all)
    (own : HasPersonal N all x p) (reach : Route (broadcasts N all) p q)
    (mem : q ∈ t.resolve) : t.key x = some p := by
  induction t with
  | leaf y k =>
    exact idx.path_key_of_separated sep ⟨y,idx.owner y k (by simp [Tree.key])⟩ own mem reach
  | node a b w ia ib =>
    have go (hit : q ∈ a.resolve ++ b.resolve) : (a.node b w).key x = some p := by
      rcases List.mem_append.mp hit with ha|hb
      · simp [Tree.key,ia h.1 idx.left ha]
      · have key := ib h.2.1 idx.right hb
        have gone := (idx.unique.2.2 x).resolve_right (by simp [key])
        simp [Tree.key,gone,key]
    match w with
    | [] | _ :: _ :: _ => exact go mem
    | [v] =>
      obtain rfl := List.mem_singleton.mp mem
      exact h.2.2 v rfl own .refl .refl
  | _ => contradiction

theorem put {v : Version P}
    (a : Through N all x p r r l) (d : Through N all x p r r b)
    (idx : Indexed N all (l.node b [v])) (exactKeys : Exact N all)
    (sep : SeparatedKeys N ops all) (reach : Route (broadcasts N all) p q)
    (edge : Edge (broadcasts N all) q r)
    (prev : v.pk = r → Through N all x p q q (l.node b [v]))
    (cover : q ∈ v.recipients → Registered N all q ∨ Internal (broadcasts N all) q →
      q ∈ l.resolve ++ b.resolve) : Through N all x p r r (l.node b [v]) := by
  refine ⟨a,d,?_⟩
  intro z single own f g
  cases single
  have mem := (idx.covered.2.2 v rfl).1
  have eq := exactKeys.loop mem f g
  obtain ⟨w,hw,hq,we⟩ := edge
  obtain rfl := sep.different.same w hw v mem (we.trans eq.symm)
  have ok := prev eq
  exact lookup (t := l.node b []) (Through.blank ok.1 ok.2.1) idx.blank sep own reach
    (cover hq (route_source (.inl (show Registered N all p from ⟨x,own⟩)) reach))

theorem issue (h : Through N all x p r r t)
    (idx : Indexed N all (t.update K u τ)) (exactKeys : Exact N all)
    (sep : SeparatedKeys N ops all) (mem : t.Member u) (pf : t.Perfect)
    (reach : Route (broadcasts N all) p q) (edge : Edge (broadcasts N all) q r)
    (prev : ∀ v ∈ (t.plan K u τ).path.layers, v.pk = r →
      Through N all x p q q (t.update K u τ))
    (dummy : ∀ j, 0 < j → j ≤ t.depth → ¬
      (Registered N all (τ.dummy j) ∨ Internal (broadcasts N all) (τ.dummy j))) :
    Through N all x p r r (t.update K u τ) := by
  induction t with
  | leaf => rw [Tree.update,Tree.install]; split <;> trivial
  | node a b w ia ib =>
    obtain ⟨y,hy⟩ := mem
    have spare := dummy (a.depth + 1) (Nat.succ_pos _) le_rfl
    rw [Tree.update,Tree.plan,Tree.install] at idx ⊢
    unfold Tree.update Tree.install at prev
    rw [Tree.plan] at prev
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some y := by simpa [Tree.key,ha] using hy
      have live : b.Member u := ⟨y,hb⟩
      simp only [ha,hb,reduceCtorEq,↓reduceIte] at idx prev ⊢
      have top : (b.update K u τ).root = some (b.plan K u τ).path.top := by
        rw [Tree.plan_top,Tree.root_update live]
      have child := ib h.2.1 idx.right live pf.2.1
        (fun z hz eq ↦ (prev z (List.mem_cons_of_mem _ hz) eq).2.1)
        (fun j hj hj' ↦ dummy j hj (by rw [Tree.depth,pf.2.2]; omega))
      refine put h.1 child idx exactKeys sep reach edge (prev _ List.mem_cons_self) ?_
      intro hq src
      exact List.mem_append.mpr (List.mem_append.mp
        (outer_recipient (r := a) (K := K) top src spare hq)).symm
    | some z =>
      have live : a.Member u := ⟨z,ha⟩
      simp only [ha,reduceCtorEq,↓reduceIte] at idx prev ⊢
      have top : (a.update K u τ).root = some (a.plan K u τ).path.top := by
        rw [Tree.plan_top,Tree.root_update live]
      have child := ia h.1 idx.left live pf.1
        (fun z hz eq ↦ (prev z (List.mem_cons_of_mem _ hz) eq).1)
        (fun j hj hj' ↦ dummy j hj (Nat.le_succ_of_le hj'))
      exact put child h.2.1 idx exactKeys sep reach edge (prev _ List.mem_cons_self) fun hq src ↦
        outer_recipient (K := K) top src spare hq
  | _ => trivial

theorem issue_at (h : Through N all x p r r (N.materialize (N.dag.past i)))
    (honest : N.Honest K ops all) (cl : N.dag.Closed all) (hi : i ∈ all)
    (exactKeys : Exact N all) (sep : SeparatedKeys N ops all)
    (reach : Route (broadcasts N all) p q) (edge : Edge (broadcasts N all) q r)
    (prev : Here N i r → Through N all x p q q (N.materialize (N.dag.atEvent i))) :
    Through N all x p r r (N.materialize (N.dag.atEvent i)) := by
  have idx := materialize_indexed honest (N.dag.event_subset cl hi)
  obtain ⟨enabled, send⟩ := honest i hi
  rw [Network.at_event,send,Action.apply_send] at idx prev ⊢
  cases ha : ops i with
  | add => exact h.add _ _
  | remove => exact h.remove _
  | update u τ =>
    rw [ha] at enabled idx prev
    refine issue h idx exactKeys sep enabled (materialize_fits _ _).perfect reach edge ?_
      (sep.spare hi _ _ ha)
    intro z hz eq
    exact prev ⟨z,by rwa [send,ha,Action.send,Message.versions],eq⟩

open Proximity

def Lift (N : Network U P) (x : U) (p r : P.PK) (s : View) : Prop :=
  ∀ xs j ys, (N.dag.batch s).sort = xs ++ j :: ys →
    ∀ u m ds, N.msg j = .update u m ds →
      u ∉ addedUsers (N.payload s) →
      let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
      t.key u ≠ none → ∀ d < t.depth, ∀ z, m.layers.reverse[d]? = some z → z.pk = r →
      (N.materialize (N.dag.atEvent j)).key x = some p →
      Together u x (d+1) (N.materialize (N.dag.past j)) →
        Shared (addedUsers (N.payload s)) u x (d+1) t

def AtBirth (N : Network U P) (all : View) (x : U) (p r : P.PK) (s : View) : Prop :=
  ∀ i ∈ s, Here N i r → Through N all x p r r (N.materialize (N.dag.atEvent i))

variable (honest : N.Honest K ops all) (cl : N.dag.Closed all)
    (exactKeys : Exact N all) (sep : SeparatedKeys N ops all) (causal : CausalKeys N all)

include honest exactKeys causal in
theorem fork (sub : s ⊆ all) (closed : N.dag.Closed s) (hf : N.dag.Fork s)
    (src : AtBirth N all x p r s) (lift : Lift N x p r s)
    (base : Through N all x p r r (N.materialize (N.dag.prior s))) :
    Through N all x p r r (N.materialize s) := by
  let t := N.materialize (N.dag.prior s)
  let M := addedUsers (N.payload s)
  have cover := materialize_indexed honest ((N.dag.prior_lt hf.1).1.trans sub)
  have idx : Indexed N all (Batch.pass t (N.payload s)) := by
    apply cover.pass
    intro z hz
    obtain ⟨j,hj,rfl⟩ := N.mem_payload.mp hz
    exact ⟨j,sub (N.dag.batch_sub _ hj),rfl⟩
  rw [Network.at_fork hf,sweep.merge idx.unique]
  suffices ∀ xs ys, (N.dag.batch s).sort = xs ++ ys →
      Through N all x p r r (sweep M (Batch.pass t (xs.map N.msg))) →
      Through N all x p r r (sweep M (Batch.pass t (N.payload s))) from
    (((this [] _ rfl (base.swept _))).reblank _).finish
  intro xs ys
  induction ys generalizing xs with
  | nil => intro eq ok; simpa only [Network.payload,eq,List.append_nil] using ok
  | cons j ys ih =>
    intro eq ok
    apply ih (xs ++ [j]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
    simp only [List.map_append,List.map_singleton,Batch.pass,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    let b := Batch.pass t (xs.map N.msg)
    change Through N all x p r r (sweep M (Batch.applyOne b (N.msg j)))
    obtain ⟨hj,_,before⟩ := sorted_prefix eq
    have mem := N.dag.batch_sub s hj
    have hj' := sub mem
    cases he : N.msg j with
    | add =>
      rw [Batch.applyOne]
      split
      · rw [sweep.add]
        exact ok.add _ _
      · exact ok
    | remove => rw [Batch.applyOne,sweep.remove]; exact ok.remove _
    | update u m ds =>
      rw [Batch.applyOne]
      by_cases mark : u ∈ M
      · rw [sweep.splice_marked mark]
        exact ok.splice_empty _ _ _
      by_cases miss : b.key u = none
      · rw [splice_of_absent miss]
        exact ok
      have ib : Indexed N all b := by
        apply cover.pass
        intro z hz
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
        exact ⟨k,sub (N.dag.batch_sub _ ((before k).mp hk).1),rfl⟩
      have dst := ib.one hj'
      rw [he,Batch.applyOne] at dst
      obtain ⟨member,len⟩ := update_shape honest hj' he
      refine ok.splice_located dst ((materialize_fits _ _).pass _).perfect ib.unique ?_
      intro d lt z atD own path last
      have hz := List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨d,atD⟩)
      have used : z ∈ (N.msg j).versions := by rwa [he,Message.versions]
      have same := exactKeys.loop (mem_broadcasts.mpr ⟨j,hj',used⟩) path last
      have sender := src j mem ⟨z,used,same⟩
      rw [Network.at_event,he,Message.apply] at sender
      obtain ⟨near,leaf⟩ := Through.locate sender (materialize_fits _ _).perfect
        (materialize_indexed honest ((closed _ mem).trans sub)).unique member len atD own path last
      have key : (N.materialize (N.dag.atEvent j)).key x = some p := by
        rw [Network.at_event,he,Message.apply]; exact leaf
      refine ⟨lift xs j ys eq u m ds he mark miss d lt z atD same key near,?_⟩
      intro old a atX route
      refine causal.agree honest sub closed eq old used route key ?_
      rw [he,Batch.applyOne]
      exact atX

variable (own : HasPersonal N all x p)

include honest cl exactKeys sep causal own in
theorem survives (sub : s ⊆ all) (closed : N.dag.Closed s)
    (route : Route (broadcasts N all) p r) (src : AtBirth N all x p r s)
    (carry : ∀ B, Barrier N.dag B s → N.dag.Fork B → Lift N x p r B) :
    Through N all x p r r (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub) (N.dag.prior_closed closed)
        (fun i hi ↦ src i (lt.1 hi))
        (fun B hb ↦ carry B (Bands.compose hb (Barrier.split_of_nonempty _ hs)))
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i,hi,eq⟩ := event
        rw [eq,N.dag.prior_event] at prev
        rw [eq]
        by_cases atI : Here N i r
        · exact src i hi atI
        rcases route.cases_tail with rfl | ⟨a,reach,edge⟩
        · have ss := N.dag.event_subset cl (sub hi)
          have localH : N.Honest K ops (N.dag.atEvent i) := fun j hj ↦ honest j (ss hj)
          apply absent exactKeys (materialize_indexed localH (Finset.Subset.refl _)).covered ss
          rintro j hj ⟨v,hv,eq⟩
          exact sep.different.separate _ ⟨x,own⟩ ⟨v,mem_broadcasts.mpr ⟨j,ss hj,hv⟩,eq⟩
        exact issue_at prev honest cl (sub hi) exactKeys sep reach edge (fun h ↦ (atI h).elim)
      have hf : N.dag.Fork s := ⟨hs,fun i hi he ↦ event ⟨i,hi,he⟩⟩
      exact fork honest exactKeys causal sub closed hf src
        (carry s ⟨Finset.Subset.refl _,fun _ hi no ↦ (no hi).elim⟩ hf) prev
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Network.start]
    exact Through.blank (by trivial) (by trivial)

variable {R : P.PK → P.PK → Prop} (use : ∀ {q r}, R q r → Edge (broadcasts N all) q r)

omit [DecidableEq U] in
include use in
theorem project (path : Relation.ReflTransGen R p q) : Route (broadcasts N all) p q := by
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (use h)

def Broken (N : Network U P) (all s : View) (x : U) (p : P.PK) (R : P.PK → P.PK → Prop) : Prop :=
  ∃ q r, R q r ∧ AtBirth N all x p q s ∧
    ∃ i ∈ s, Here N i r ∧ ¬ Here N i q ∧
    ¬ Through N all x p q q (N.materialize (N.dag.atEvent i)) ∧
    ∃ B, Barrier N.dag B (N.dag.past i) ∧ N.dag.Fork B ∧ ¬ Lift N x p q B

include honest cl exactKeys sep causal own use in
theorem first_break (sub : s ⊆ all) (closed : N.dag.Closed s)
    (path : Relation.ReflTransGen R p r) :
    AtBirth N all x p r s ∨ Broken N all s x p R := by
  induction path with
  | refl =>
    left
    rintro i hi ⟨v,hv,eq⟩
    exact (sep.different.separate _ ⟨x,own⟩ ⟨v,mem_broadcasts.mpr ⟨i,sub hi,hv⟩,eq⟩).elim
  | @tail q r path edge ih =>
    rcases ih with earlier|bad
    · by_cases yes : AtBirth N all x p r s
      · exact .inl yes
      right
      unfold AtBirth at yes
      push Not at yes
      obtain ⟨i,hi,here,no⟩ := yes
      have past := closed i hi
      have localH : N.Honest K ops (N.dag.past i) := fun j hj ↦ honest j (sub (past hj))
      have base : Through N all x p r r (N.materialize (N.dag.past i)) := by
        apply absent exactKeys (materialize_indexed localH (Finset.Subset.refl _)).covered (past.trans sub)
        intro j hj other
        exact (N.dag.ranked hj).ne (exactKeys.same (sub (past hj)) (sub hi) other here)
      have reach := project use path
      have gap : ¬ Through N all x p q q (N.materialize (N.dag.atEvent i)) :=
        fun prev ↦ no (issue_at base honest cl (sub hi) exactKeys sep reach (use edge) fun _ ↦ prev)
      refine ⟨q,r,edge,earlier,i,hi,here,fun src ↦ gap (earlier i hi src),gap,?_⟩
      by_contra! ok
      apply gap
      apply survives honest cl exactKeys sep causal own (N.dag.event_subset cl (sub hi))
        (N.dag.event_closed _) reach (fun j hj ↦ earlier j (N.dag.event_subset closed hi hj))
      intro B bar hf
      have incl : B ⊆ N.dag.past i := by
        intro j hj
        rcases Finset.mem_insert.mp (bar.sub hj) with also|inPast
        · subst j
          have le : N.dag.atEvent i ⊆ B :=
            N.dag.event_subset (Bands.closed bar (N.dag.event_closed _)) hj
          exact (hf.2 i hj (Finset.Subset.antisymm bar.sub le)).elim
        exact inPast
      exact ok B (bar.restrict incl (Finset.subset_insert _ _)) hf
    exact .inr bad

include honest cl exactKeys sep causal own use in
theorem to_root (hi : i ∈ all) (sent : ops i = .update u τ)
    (path : Relation.ReflTransGen R p (τ.key (N.materialize (N.dag.past i)).depth))
    (lost : (N.materialize (N.dag.atEvent i)).key x ≠ some p) :
    Broken N all (N.dag.atEvent i) x p R := by
  refine (first_break honest cl exactKeys sep causal own use
    (N.dag.event_subset cl hi) (N.dag.event_closed _) path).resolve_left ?_
  intro src
  obtain ⟨⟨v,hv,eq⟩,root⟩ := head_layer hi honest sent
  have h := src i (Finset.mem_insert_self ..)
    ⟨v,List.mem_iff_getElem?.mpr ⟨0,hv⟩,eq⟩
  apply lost
  have space := materialize_space N (N.dag.atEvent i)
  generalize N.materialize (N.dag.atEvent i) = tree at h root space ⊢
  cases tree with
  | node a b w =>
    match w with
    | [z] =>
      have same := Option.some.inj root
      rw [← same] at h
      exact h.2.2 z rfl own .refl .refl
    | [] | _ :: _ :: _ => contradiction
  | _ => contradiction

end ChosenPath

namespace Live.Wide.Select.Levels.TracePlan

open Origin

variable {m n h : Nat} {v : BeeKEM.Sample (User m) P}
    {d : Draw P m n h} {hh : 0 < h}

theorem exact_path (alloc : Allocated hh d v) (inj : Function.Injective (table d)) :
    ChosenPath.Exact v.net v.seen := by
  constructor
  · rintro i j r hi hj ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp hb
    have src : IssuedAt v.net v.ops v.seen r (.layer i s) := ⟨hi,a,hs,ea⟩
    have dst : IssuedAt v.net v.ops v.seen r (.layer j t) := ⟨hj,b,ht,eb⟩
    cases layer_unique alloc inj src dst
    rfl
  · intro z r mem f g
    obtain ⟨j,hj,hz⟩ := mem_broadcasts.mp mem
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hz
    have dst : IssuedAt v.net v.ops v.seen z.pk (.layer j k) := ⟨hj,z,hk,rfl⟩
    obtain ⟨a,ha,left⟩ := route_lift alloc inj f dst
    obtain ⟨b,hb,right⟩ := route_lift alloc inj g ha
    obtain rfl := layer_unique alloc inj dst hb
    have eq := Classical.byContradiction (fun ne ↦
      (Ancestor.shorter left ne).not_ge (Ancestor.height right))
    subst a
    exact dst.value ha

end Live.Wide.Select.Levels.TracePlan

end Proofs.BeeKEM.Security
