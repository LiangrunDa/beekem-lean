module

public import Proofs.BeeKEM.Security.GeneralWalletLog
public import Proofs.BeeKEM.Security.GeneralSelectWitness
public import Proofs.BeeKEM.Security.GeneralSelectCounter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.TwoHeads

variable {U : Type} {g : DAG} {qs : List (Query U)} {x : U} {s t : View}
  {c o r h k : Nat}

def Permitted (g : DAG) (qs : List (Query U)) (k : Nat) (x : U) (s : View) : Prop :=
  ∀ a n c, Query.challenge a n c ∈ qs → ∀ o ∈ ctou g qs s,
    FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o

def One (g : DAG) (s : View) : Prop := s = ∅ ∨ ∃ h, s = g.atEvent h

theorem One.closed (hs : One g s) : g.Closed s := by
  rcases hs with rfl | ⟨h,rfl⟩
  · exact fun i hi ↦ (Finset.notMem_empty i hi).elim
  exact g.event_closed h

theorem permit_empty : Permitted g qs k x ∅ := by
  intro _ _ _ _ i hi
  exact (Finset.notMem_empty i (ctou_seen hi).1).elim

theorem head_eq (head : Head g (g.atEvent h) r) : r = h :=
  (Finset.mem_insert.mp head.1).resolve_right (head.2 h (Finset.mem_insert_self ..))

theorem latest_mono (small : s ⊆ t) (closed : g.Closed s)
    (old : h ∈ s) (latest : LatestAt g qs s h o) : LatestAt g qs t h o := by
  refine ⟨small latest.1,latest.2.1,latest.2.2.1,?_⟩
  intro j _ hj
  exact latest.2.2.2 j (g.event_subset closed old hj) hj

theorem Permitted.at_head (yes : Permitted g qs k x s) (closed : g.Closed s)
    (head : Head g s h) : Permitted g qs k x (g.atEvent h) := by
  rintro a n c ask i ⟨r,top,latest⟩
  have eq := head_eq top
  subst r
  exact yes a n c ask i ⟨h,head,latest_mono (g.event_subset closed head.1)
    (g.event_closed _) (Finset.mem_insert_self ..) latest⟩

theorem Permitted.union (left : Permitted g qs k x s) (right : Permitted g qs k x t)
    (cs : g.Closed s) (ct : g.Closed t) : Permitted g qs k x (s ∪ t) := by
  rintro a n c ask i ⟨h,head,seen,prior,up,last⟩
  rcases Finset.mem_union.mp head.1 with hs | ht
  · refine left a n c ask i ⟨h,⟨hs,?_⟩,g.event_subset cs hs prior,prior,up,?_⟩
    · exact fun j hj ↦ head.2 j (Finset.mem_union_left _ hj)
    · exact fun j hj ↦ last j (Finset.mem_union_left _ hj)
  · refine right a n c ask i ⟨h,⟨ht,?_⟩,g.event_subset ct ht prior,prior,up,?_⟩
    · exact fun j hj ↦ head.2 j (Finset.mem_union_right _ hj)
    · exact fun j hj ↦ last j (Finset.mem_union_right _ hj)

theorem Permitted.at_last (yes : Permitted g qs k x s) (closed : g.Closed s)
    (hit : r ∈ s) (own : Query.update x r ∈ qs)
    (dominates : ∀ j ∈ s, Query.update x j ∈ qs → j ∈ g.atEvent r) :
    Permitted g qs k x (g.atEvent r) := by
  rintro a n c ask i ⟨h,top,latest⟩
  have eq := head_eq top
  subst h
  have uj : IsUpdate qs r := ⟨x,own⟩
  have idr := (latestAt_update top.1 uj).mp latest
  subst i
  obtain ⟨o,ho,ro⟩ := ctou_covers (g := g) hit uj
  have seen := g.event_subset closed (ctou_seen ho).1
  rcases yes a n c ask o ho with ⟨pos,f,ch,first,last⟩ | ⟨j,u,p,q⟩ | ⟨pos,f,ch,last,u,v⟩
  · exact .inl ⟨pos,f,ch,first,dominates _ (seen last) (ch.present _)⟩
  · exact .inr (.inl ⟨j,u,before_of_at_before ro p,q⟩)
  · have endAt := dominates _ (seen last) (ch.present _)
    have startAt := ch.before_end pos endAt ⟨0,pos⟩
    have diff : c ≠ r := by
      rintro rfl
      exact (Finset.mem_insert.mp startAt).elim (Ne.symm u.1) u.2.2
    exact .inr (.inr ⟨pos,f,ch,endAt,u,diff,
      fun pr ↦ v.2.1 (before_of_before_at pr ro),
      fun pr ↦ u.2.2 (before_of_at_before startAt pr)⟩)

theorem owner_view (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (yes : Permitted g qs k x s) :
    ∃ b, One g b ∧ b ⊆ s ∧ Permitted g qs k x b ∧ rotations qs s x ⊆ b := by
  by_cases ne : (rotations qs s x).Nonempty
  · let r := (rotations qs s x).max' ne
    have mem : r ∈ rotations qs s x := Finset.max'_mem _ _
    obtain ⟨hit,own⟩ := mem_rotations.mp mem
    have last (j) (hj : j ∈ s) (up : Query.update x j ∈ qs) : j ∈ g.atEvent r := by
      by_contra no
      have lt := (log.order x s leak r hit own).before hj up no
      exact (g.ranked lt).not_ge (Finset.le_max' _ j (mem_rotations.mpr ⟨hj,up⟩))
    have closed := log.closed x s leak
    refine ⟨g.atEvent r,.inr ⟨r,rfl⟩,g.event_subset closed hit,
      yes.at_last closed hit own last,?_⟩
    exact fun j hj ↦ last j (mem_rotations.mp hj).1 (mem_rotations.mp hj).2
  exact ⟨∅,.inl rfl,Finset.empty_subset _,permit_empty,fun i hi ↦ (ne ⟨i,hi⟩).elim⟩

theorem some_head (hit : r ∈ s) (g : DAG) : ∃ h, Head g s h ∧ r ∈ g.atEvent h := by
  let above := s.filter fun i ↦ r ∈ g.atEvent i
  have ne : above.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hit,Finset.mem_insert_self ..⟩⟩
  let h := above.max' ne
  have mem : h ∈ above := Finset.max'_mem _ _
  obtain ⟨hs,prior⟩ := Finset.mem_filter.mp mem
  refine ⟨h,⟨hs,?_⟩,prior⟩
  intro j hj old
  have before := g.event_subset (g.event_closed j) (Finset.mem_insert_of_mem old) prior
  have aboveJ : j ∈ above := Finset.mem_filter.mpr ⟨hj,before⟩
  exact (g.ranked old).not_ge (Finset.le_max' above j aboveJ)

variable [DecidableEq U]

theorem added_view (yes : Permitted g qs k x s) (closed : g.Closed s) :
    ∃ t, One g t ∧ t ⊆ s ∧ Permitted g qs k x t ∧
      (∀ b, t ⊆ b → b ⊆ s → Scan.lastAdd qs b x = Scan.lastAdd qs s x) := by
  by_cases ne : (Scan.added qs s x).Nonempty
  · let j := (Scan.added qs s x).max' ne
    have hit : j ∈ Scan.added qs s x := Finset.max'_mem _ _
    obtain ⟨js,inv⟩ := Scan.mem_added.mp hit
    obtain ⟨h,head,here⟩ := some_head js g
    refine ⟨g.atEvent h,.inr ⟨h,rfl⟩,g.event_subset closed head.1,
      yes.at_head closed head,?_⟩
    intro b tb bs
    unfold Scan.lastAdd
    apply le_antisymm
    · refine Finset.sup_le fun i hi ↦ Finset.le_sup (f := id) ?_
      exact Scan.mem_added.mpr ⟨bs (Scan.mem_added.mp hi).1,(Scan.mem_added.mp hi).2⟩
    · refine Finset.sup_le fun i hi ↦ ?_
      have now : j ∈ Scan.added qs b x := Scan.mem_added.mpr ⟨tb here,inv⟩
      exact (Finset.le_max' _ i hi).trans (Finset.le_sup (f := id) now)
  refine ⟨∅,.inl rfl,Finset.empty_subset _,permit_empty,?_⟩
  intro b _ bs
  have nb : ¬ (Scan.added qs b x).Nonempty := by
    rintro ⟨j,hj⟩
    obtain ⟨hb,inv⟩ := Scan.mem_added.mp hj
    exact ne ⟨j,Scan.mem_added.mpr ⟨bs hb,inv⟩⟩
  simp [Scan.lastAdd,Finset.not_nonempty_iff_eq_empty.mp nb,
    Finset.not_nonempty_iff_eq_empty.mp ne]

theorem projection (log : Actual g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) :
    ∃ b t, One g b ∧ One g t ∧ b ∪ t ⊆ s ∧ Permitted g qs k x (b ∪ t) ∧
      Scan.later qs (b ∪ t) x (Scan.lastAdd qs (b ∪ t) x) =
        Scan.later qs s x (Scan.lastAdd qs s x) ∧
      ∀ i ∈ s, Query.update x i ∈ qs →
        i ∈ b ∪ t ∧ Scan.issuedAfter qs (b ∪ t) x i ≤ Scan.issuedAfter qs s x i := by
  have yes : Permitted g qs k x s := fun a n c ask ↦ safe a n c ask _ _ leak
  obtain ⟨b,ob,bs,pb,own⟩ := owner_view log leak yes
  obtain ⟨t,ot,ts,pt,last⟩ := added_view yes (log.closed x s leak)
  have sub := Finset.union_subset bs ts
  have active : rotations qs (b ∪ t) x = rotations qs s x := by
    ext j
    rw [mem_rotations,mem_rotations]
    exact ⟨fun h ↦ ⟨sub h.1,h.2⟩,
      fun h ↦ ⟨Finset.mem_union_left _ (own (mem_rotations.mpr h)),h.2⟩⟩
  refine ⟨b,t,ob,ot,sub,pb.union pt ob.closed ot.closed,?_,?_⟩
  · rw [Scan.later_eq,Scan.later_eq,active,last _ (Finset.subset_union_right) sub]
  · intro i hi up
    refine ⟨Finset.mem_union_left _ (own (mem_rotations.mpr ⟨hi,up⟩)),?_⟩
    apply Finset.card_le_card
    intro j hj
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hj
    obtain ⟨seen,issued⟩ := Scan.mem_personalEvents.mp mem
    exact Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨sub seen,issued⟩,lt⟩

#print axioms projection

noncomputable def upper (g : DAG) (qs : List (Query U)) (k : Nat) (x : U) (s : View) :
    View := by
  classical
  exact s.filter fun i ↦ ∃ h ∈ s, Permitted g qs k x (g.atEvent h) ∧ i ∈ g.atEvent h

variable {i j : Nat} {p p' : View}

omit [DecidableEq U] in
theorem mem_upper : i ∈ upper g qs k x s ↔
    i ∈ s ∧ ∃ h ∈ s, Permitted g qs k x (g.atEvent h) ∧ i ∈ g.atEvent h := by
  classical
  unfold upper
  exact Finset.mem_filter

omit [DecidableEq U] in
theorem upper_sub : upper g qs k x s ⊆ s := fun _ hi ↦ (mem_upper.mp hi).1

omit [DecidableEq U] in
theorem upper_closed (closed : g.Closed s) : g.Closed (upper g qs k x s) := by
  intro i hi j hj
  obtain ⟨si,h,hs,good,ih⟩ := mem_upper.mp hi
  exact mem_upper.mpr ⟨closed _ si hj,h,hs,good,(g.event_closed h) _ ih hj⟩

omit [DecidableEq U] in
theorem upper_mono (incl : s ⊆ t) : upper g qs k x s ⊆ upper g qs k x t := by
  intro i hi
  obtain ⟨si,h,hs,good,ih⟩ := mem_upper.mp hi
  exact mem_upper.mpr ⟨incl si,h,incl hs,good,ih⟩

omit [DecidableEq U] in
theorem upper_valid (closed : g.Closed s) : Permitted g qs k x (upper g qs k x s) := by
  rintro a n c ask i ⟨r,head,_,ir,up,last⟩
  obtain ⟨_,h,hs,good,rh⟩ := mem_upper.mp head.1
  have kept : g.atEvent h ⊆ upper g qs k x s :=
    fun _ z ↦ mem_upper.mpr ⟨g.event_subset closed hs z,h,hs,good,z⟩
  have eq := (Finset.mem_insert.mp rh).resolve_right (head.2 h (kept (Finset.mem_insert_self ..)))
  subst r
  refine good a n c ask i ⟨h,⟨Finset.mem_insert_self ..,?_⟩,ir,ir,up,?_⟩
  · exact fun _ hj hj' ↦ g.not_past h (before_of_before_at hj' hj)
  · exact fun j hj ↦ last j (kept hj)

omit [DecidableEq U] in
theorem Permitted.le_upper (good : Permitted g qs k x t) (closed : g.Closed t)
    (incl : t ⊆ s) : t ⊆ upper g qs k x s := by
  intro i hi
  obtain ⟨h,head,old⟩ := some_head hi g
  exact mem_upper.mpr ⟨incl hi,h,incl head.1,good.at_head closed head,old⟩

omit [DecidableEq U] in
theorem upper_step (closed : g.Closed s) (prior : g.past h ⊆ s) :
    i ∈ upper g qs k x (insert h s) ↔
    i ∈ upper g qs k x s ∨ (Permitted g qs k x (g.atEvent h) ∧ i ∈ g.atEvent h) := by
  constructor
  · intro hi
    obtain ⟨_,r,hr,ok,ir⟩ := mem_upper.mp hi
    rcases Finset.mem_insert.mp hr with eq|inS
    · subst r
      exact Or.inr ⟨ok,ir⟩
    · exact Or.inl (mem_upper.mpr ⟨g.event_subset closed inS ir,r,inS,ok,ir⟩)
  · rintro (old|⟨ok,ir⟩)
    · exact upper_mono (Finset.subset_insert _ _) old
    · exact mem_upper.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_self h s,prior.trans (Finset.subset_insert h s)⟩ ir,
        h,Finset.mem_insert_self ..,ok,ir⟩

omit [DecidableEq U] in
theorem one_update (up : IsUpdate qs o)
    (ok : ∀ a n c, Query.challenge a n c ∈ qs →
      FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o) :
    Permitted g qs k x (g.atEvent o) := by
  rintro a n c ask i ⟨r,top,latest⟩
  have eq := head_eq top
  subst r
  have io := (latestAt_update top.1 up).mp latest
  subst i
  exact ok _ _ _ ask

omit [DecidableEq U] in

theorem structural_tail (closed : g.Closed s) (prior : g.past h ⊆ s)
    (structural : ¬ IsUpdate qs h) (old : i ∉ upper g qs k x s)
    (new : i ∈ upper g qs k x (insert h s))
    (seen : j ∈ g.atEvent h) (up : IsUpdate qs j) : i ∉ g.atEvent j := by
  intro earlier
  obtain ⟨ok,_⟩ := ((upper_step closed prior).mp new).resolve_left old
  obtain ⟨o,ho,jo⟩ := ctou_covers (g := g) seen up
  obtain ⟨oh,rot⟩ := ctou_seen ho
  have os := prior ((Finset.mem_insert.mp oh).resolve_left
    (fun eq ↦ structural (eq ▸ rot)))
  have io := g.event_subset (g.event_closed o) jo earlier
  have good : Permitted g qs k x (g.atEvent o) :=
    one_update rot (fun a n c ask ↦ ok a n c ask _ ho)
  exact old (mem_upper.mpr ⟨g.event_subset closed os io,o,os,good,io⟩)

theorem lastAdd_mono (incl : s ⊆ t) : Scan.lastAdd qs s x ≤ Scan.lastAdd qs t x := by
  unfold Scan.lastAdd
  refine Finset.sup_le fun i hi ↦ Finset.le_sup (f := id) ?_
  obtain ⟨hs,add⟩ := Scan.mem_added.mp hi
  exact Scan.mem_added.mpr ⟨incl hs,add⟩

theorem later_mono (own : rotations qs s x ⊆ t) (earlier : i ≤ j) :
    Scan.later qs s x j ≤ Scan.later qs t x i := by
  rw [Scan.later_eq,Scan.later_eq]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨yes,lt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr
    ⟨mem_rotations.mpr ⟨own yes,(mem_rotations.mp yes).2⟩,earlier.trans_lt lt⟩

def MayKeep (g : DAG) (qs : List (Query U)) (k : Nat) (x : U) (p s : View) : Prop :=
  ∃ t, g.Closed t ∧ p ⊆ t ∧ t ⊆ s ∧ Permitted g qs k x t ∧
    Scan.later qs t x (Scan.lastAdd qs t x) < k

theorem mayKeep_iff (closed : g.Closed s) (own : rotations qs s x ⊆ p) :
    MayKeep g qs k x p s ↔ p ⊆ upper g qs k x s ∧
      Scan.later qs (upper g qs k x s) x (Scan.lastAdd qs (upper g qs k x s) x) < k := by
  constructor
  · rintro ⟨t,ct,pt,ts,ok,small⟩
    have sub := ok.le_upper ct ts
    have contain : rotations qs (upper g qs k x s) x ⊆ t := by
      intro j hj
      obtain ⟨hs,up⟩ := mem_rotations.mp hj
      exact pt (own (mem_rotations.mpr ⟨upper_sub hs,up⟩))
    exact ⟨pt.trans sub,lt_of_le_of_lt (later_mono contain (lastAdd_mono sub)) small⟩
  · rintro ⟨sub,small⟩
    exact ⟨_,upper_closed closed,sub,upper_sub,upper_valid closed,small⟩

omit [DecidableEq U] in
theorem new_part (closed : g.Closed s) (prior : g.past h ⊆ s)
    (old : i ∉ upper g qs k x s) (new : i ∈ upper g qs k x (insert h s)) :
    Permitted g qs k x (g.atEvent h) ∧ i ∈ g.atEvent h :=
  ((upper_step closed prior).mp new).resolve_left old

theorem first_possible (closed : g.Closed s) (prior : g.past h ⊆ s)
    (own : rotations qs (insert h s) x ⊆ p') (grow : p ⊆ p')
    (old : ¬ MayKeep g qs k x p s) (new : MayKeep g qs k x p' (insert h s)) :
    Permitted g qs k x (g.atEvent h) ∧
      ((∃ i ∈ p, i ∉ upper g qs k x s ∧ i ∈ g.atEvent h) ∨
      (p ⊆ upper g qs k x s ∧ ∃ i ∈ g.atEvent h, i ∉ upper g qs k x s ∧
        (∃ a, Query.add a x i ∈ qs) ∧ Scan.lastAdd qs (upper g qs k x s) x < i)) := by
  have big : g.Closed (insert h s) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact prior.trans (Finset.subset_insert _ _)
    exact (closed i hs).trans (Finset.subset_insert _ _)
  obtain ⟨sub,small⟩ := (mayKeep_iff big own).mp new
  by_cases full : p ⊆ upper g qs k x s
  · have less : Scan.lastAdd qs (upper g qs k x s) x <
        Scan.lastAdd qs (upper g qs k x (insert h s)) x := by
      by_contra! ge
      have included := upper_mono (g := g) (qs := qs) (k := k) (x := x)
        (Finset.subset_insert h s)
      have contains : rotations qs (upper g qs k x s) x ⊆ upper g qs k x (insert h s) :=
        fun j hj ↦ included (mem_rotations.mp hj).1
      exact old ⟨_,upper_closed closed,full,upper_sub,upper_valid closed,
        lt_of_le_of_lt (later_mono contains ge) small⟩
    obtain ⟨i,hi,lt⟩ := Finset.lt_sup_iff.mp less
    obtain ⟨mem,inv⟩ := Scan.mem_added.mp hi
    have off : i ∉ upper g qs k x s := by
      intro inside
      exact lt.not_ge (Finset.le_sup (f := id) (Scan.mem_added.mpr ⟨inside,inv⟩))
    obtain ⟨good,seen⟩ := new_part closed prior off mem
    exact ⟨good,.inr ⟨full,i,seen,off,inv,lt⟩⟩
  · obtain ⟨i,ip,off⟩ := Finset.not_subset.mp full
    obtain ⟨good,seen⟩ := new_part closed prior off (sub (grow ip))
    exact ⟨good,.inl ⟨i,ip,off,seen⟩⟩

#print axioms mayKeep_iff
#print axioms first_possible
#print axioms structural_tail

structure Last (g : DAG) (qs : List (Query U)) (x : U) (s : View) (r : Nat) : Prop where
  mem : r ∈ s
  own : Query.update x r ∈ qs
  all : ∀ i ∈ s, Query.update x i ∈ qs → i ∈ g.atEvent r

omit [DecidableEq U] in
theorem Last.restrict (last : Last g qs x s r) (small : t ⊆ s)
    (mine : rotations qs s x ⊆ t) : Last g qs x t r :=
  ⟨mine (mem_rotations.mpr ⟨last.mem,last.own⟩),last.own,fun i hi ↦ last.all i (small hi)⟩

omit [DecidableEq U] in
theorem Last.allowed (last : Last g qs x s r) (small : t ⊆ s)
    (mine : rotations qs s x ⊆ t) (closed : g.Closed t) (yes : Permitted g qs k x t) :
    Permitted g qs k x (g.atEvent r) := by
  have l := last.restrict small mine
  exact yes.at_last closed l.mem l.own l.all

def PossibleInitial (g : DAG) (qs : List (Query U)) (k : Nat) (x : U) (s : View) :=
  MayKeep g qs k x (rotations qs s x) s

def PossibleRotation (g : DAG) (qs : List (Query U)) (k : Nat) (x : U) (s : View)
    (e : Nat) : Prop :=
  ∃ t, g.Closed t ∧ rotations qs s x ⊆ t ∧ t ⊆ s ∧ Permitted g qs k x t ∧
    e ∈ rotations qs t x ∧ Scan.issuedAfter qs t x e < k

theorem possibleRotation_iff (closed : g.Closed s) (last : Last g qs x s r) :
    PossibleRotation g qs k x s i ↔ Permitted g qs k x (g.atEvent r) ∧
      i ∈ rotations qs (g.atEvent r) x ∧ Scan.issuedAfter qs (g.atEvent r) x i < k := by
  constructor
  · rintro ⟨t,ct,mine,small,ok,ri,low⟩
    obtain ⟨it,up⟩ := mem_rotations.mp ri
    have cut := g.event_subset ct (last.restrict small mine).mem
    refine ⟨last.allowed small mine ct ok,
      mem_rotations.mpr ⟨last.all _ (small it) up,up⟩,lt_of_le_of_lt ?_ low⟩
    apply Finset.card_le_card
    intro j hj
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hj
    obtain ⟨seen,issued⟩ := Scan.mem_personalEvents.mp mem
    exact Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨cut seen,issued⟩,lt⟩
  · rintro ⟨ok,ri,low⟩
    refine ⟨g.atEvent r,g.event_closed r,?_,g.event_subset closed last.mem,ok,ri,low⟩
    exact fun j hj ↦ last.all j (mem_rotations.mp hj).1 (mem_rotations.mp hj).2

omit [DecidableEq U] in
theorem rotations_step (off : Query.update x h ∉ qs) :
    rotations qs (insert h s) x = rotations qs s x := by
  ext j
  rw [mem_rotations,mem_rotations]
  exact ⟨fun h' ↦ ⟨(Finset.mem_insert.mp h'.1).resolve_left
    (fun e ↦ off (e ▸ h'.2)),h'.2⟩,
    fun h' ↦ ⟨Finset.mem_insert_of_mem h'.1,h'.2⟩⟩

theorem initial_persists (yes : PossibleInitial g qs k x s) (off : Query.update x h ∉ qs) :
    PossibleInitial g qs k x (insert h s) := by
  obtain ⟨t,ct,mine,small,ok,low⟩ := yes
  exact ⟨t,ct,by rwa [rotations_step off],small.trans (Finset.subset_insert _ _),ok,low⟩

theorem rotation_unchanged (closed : g.Closed s) (big : g.Closed (insert h s))
    (last : Last g qs x s r) (off : Query.update x h ∉ qs) :
    PossibleRotation g qs k x (insert h s) i ↔ PossibleRotation g qs k x s i := by
  have still : Last g qs x (insert h s) r := by
    refine ⟨Finset.mem_insert_of_mem last.mem,last.own,?_⟩
    intro a ha up
    exact last.all a ((Finset.mem_insert.mp ha).resolve_left (fun e ↦ off (e ▸ up))) up
  rw [possibleRotation_iff big still,possibleRotation_iff closed last]

section
variable {m : Nat} {qs' : List (Query (User m))} {u : User m}

theorem exists_last (log : EntryLog g qs') (domain : Positive g s)
    (seen : (rotations qs' s u).Nonempty) : ∃ j, Last g qs' u s j := by
  let j := (rotations qs' s u).max' seen
  have mem : j ∈ rotations qs' s u := Finset.max'_mem _ _
  obtain ⟨hit,own⟩ := mem_rotations.mp mem
  have pos := domain.pos _ hit
  refine ⟨j,hit,own,?_⟩
  intro i hi up
  exact log.prefix (log.toActual.event pos ⟨u,own⟩) (Finset.mem_insert_self ..)
    own (domain.pos _ hi) up (Finset.le_max' _ i (mem_rotations.mpr ⟨hi,up⟩))

theorem initial_opens (log : EntryLog g qs') (domain : Positive g (insert h s))
    (closed : g.Closed s) (prior : g.past h ⊆ s)
    (old : ¬ PossibleInitial g qs' k u s) (new : PossibleInitial g qs' k u (insert h s)) :
    Permitted g qs' k u (g.atEvent h) ∧
      (Query.update u h ∈ qs' ∨
        ∃ i ∈ g.atEvent h, (∃ a, Query.add a u i ∈ qs') ∧
          i ∉ upper g qs' k u s ∧ i ∈ upper g qs' k u (insert h s) ∧
            Scan.lastAdd qs' (upper g qs' k u s) u < i) := by
  have mono : rotations qs' s u ⊆ rotations qs' (insert h s) u := by
    intro i hi
    obtain ⟨si,up⟩ := mem_rotations.mp hi
    exact mem_rotations.mpr ⟨Finset.mem_insert_of_mem si,up⟩
  obtain ⟨ok,why⟩ := first_possible closed prior (Finset.Subset.refl _) mono old new
  refine ⟨ok,?_⟩
  by_cases own : Query.update u h ∈ qs'
  · exact .inl own
  right
  rcases why with ⟨i,seen,bad,_⟩ | ⟨_,i,hit,bad,inv,lt⟩
  · obtain ⟨r,last⟩ := exists_last log domain ⟨i,mono seen⟩
    obtain ⟨t,ct,mine,small,good,_⟩ := new
    have permitted := last.allowed small mine ct good
    have rs := (Finset.mem_insert.mp last.mem).resolve_left (fun e ↦ own (e ▸ last.own))
    obtain ⟨is,up⟩ := mem_rotations.mp seen
    exact (bad (mem_upper.mpr ⟨is,r,rs,permitted,
      last.all _ (Finset.mem_insert_of_mem is) up⟩)).elim
  exact ⟨i,hit,inv,bad,(upper_step closed prior).mpr (.inr ⟨ok,hit⟩),lt⟩

end

#print axioms possibleRotation_iff
#print axioms initial_persists
#print axioms rotation_unchanged
#print axioms initial_opens

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.TwoHeads
