module

public import Scratch.BeeKEMPPT.Research.lineage.Projection
public import Scratch.BeeKEMPPT.Research.lineage.LateWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow

open Finset Proximity TwoHeads

variable {U : Type} [DecidableEq U] {P : Suite} {v : BeeKEM.Sample U P}
  {s t b d p : View} {x : U} {a i k : Nat} {qs : List (Query U)}

structure Slice (N : Network U P) (all : View) (x : U) (a : Nat) (s : View) : Prop where
  sub : s ⊆ all
  closed : N.dag.Closed s
  live : (N.materialize s).Member x
  mem : a ∈ s
  add : (N.msg a).Adds x
  last : ∀ j ∈ s, (N.msg j).Adds x → j ≤ a

theorem closed_union {g : DAG} (cs : g.Closed s) (ct : g.Closed t) : g.Closed (s ∪ t) := by
  intro j hj
  rcases mem_union.mp hj with hs | ht
  · exact (cs _ hs).trans subset_union_left
  exact (ct _ ht).trans subset_union_right

theorem initial_slice (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x) :
    Slice v.net v.seen x a (v.net.dag.atEvent a) :=
  ⟨v.net.dag.event_subset v.closed ha,v.net.dag.event_closed _,add_live ha add,
    mem_insert_self ..,add,fun _ hj _ ↦ (mem_insert.mp hj).elim Eq.le
      (fun h ↦ (v.net.dag.ranked h).le)⟩

theorem Slice.restrict (left : Slice v.net v.seen x a s) (inc : t ⊆ s)
    (ct : v.net.dag.Closed t) (ha : a ∈ t) : Slice v.net v.seen x a t :=
  ⟨inc.trans left.sub,ct,(project left.sub left.live left.mem left.add left.last).2 _ inc ct ha,
    ha,left.add,fun _ hi ↦ left.last _ (inc hi)⟩

theorem Slice.union (left : Slice v.net v.seen x a s) (right : Slice v.net v.seen x a t) :
    Slice v.net v.seen x a (s ∪ t) := by
  have sub := union_subset left.sub right.sub
  have atA : a ∈ s ∪ t := mem_union_left _ left.mem
  refine ⟨sub,closed_union left.closed right.closed,?_,atA,left.add,
    fun j hj ↦ (mem_union.mp hj).elim (left.last j) (right.last j)⟩
  have both : ∃ q, Barrier v.net.dag q s ∧ Barrier v.net.dag q t ∧ a ∉ q ∧
      ∀ i ∈ s ∪ t, (v.net.msg i).Removes x → i ∈ q := by
    have common (j) (hj : j ∈ s ∪ t) (rem : (v.net.msg j).Removes x) :
        j ∈ v.net.dag.past a := by
      rcases mem_union.mp hj with hs | ht
      · exact (project left.sub left.live left.mem left.add left.last).1 j hs rem
      exact (project right.sub right.live right.mem right.add right.last).1 j ht rem
    obtain ⟨u,us,au,olds⟩ := before_last left.sub left.live left.mem left.last
    obtain ⟨z,zt,az,oldt⟩ := before_last right.sub right.live right.mem right.last
    have ut := (us.prior _ left.mem au).trans (right.closed _ right.mem)
    have zs := (zt.prior _ right.mem az).trans (left.closed _ left.mem)
    by_cases le : u ⊆ z
    · exact ⟨u,us,Bands.compose (us.restrict le zs) zt,au,fun j hj rem ↦
        olds _ (left.closed _ left.mem (common j hj rem)) rem⟩
    obtain ⟨j,hj,no⟩ := not_subset.mp le
    have back := (zt.prior _ (ut hj) no).trans (Bands.closed us left.closed j hj)
    exact ⟨z,Bands.compose (zt.restrict back ut) us,zt,az,fun j h rem ↦
      oldt _ (right.closed _ right.mem (common j h rem)) rem⟩
  obtain ⟨q,l,r,out,old⟩ := both
  have barrier : Barrier v.net.dag q (s ∪ t) :=
    ⟨l.sub.trans subset_union_left,
      fun j hj ↦ (mem_union.mp hj).elim (l.prior j) (r.prior j)⟩
  exact (after_cut sub barrier old).mpr (.inr ⟨a,atA,out,left.add⟩)

noncomputable def bounds (N : Network U P) (all : View) (x : U) (a : Nat) : View := by
  classical
  exact all.filter fun i ↦ Slice N all x a (N.dag.atEvent a ∪ N.dag.atEvent i)

theorem mem_bounds {N : Network U P} {all : View} :
    i ∈ bounds N all x a ↔ i ∈ all ∧ Slice N all x a (N.dag.atEvent a ∪ N.dag.atEvent i) := by
  classical
  exact Finset.mem_filter

theorem Slice.le_bounds (h : Slice v.net v.seen x a s) : s ⊆ bounds v.net v.seen x a :=
  fun _ hi ↦ mem_bounds.mpr ⟨h.sub hi,h.restrict
    (union_subset (v.net.dag.event_subset h.closed h.mem) (v.net.dag.event_subset h.closed hi))
    (closed_union (v.net.dag.event_closed _) (v.net.dag.event_closed _))
    (mem_union_left _ (mem_insert_self ..))⟩

theorem bounds_slice (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x) :
    Slice v.net v.seen x a (bounds v.net v.seen x a) := by
  have cover (r : View) (inside : r ⊆ bounds v.net v.seen x a) :
      ∃ z, Slice v.net v.seen x a z ∧ r ⊆ z := by
    induction r using Finset.induction_on with
    | empty => exact ⟨_,initial_slice ha add,empty_subset _⟩
    | @insert i r _ ih =>
      obtain ⟨z,good,large⟩ := ih ((subset_insert _ _).trans inside)
      have extra := (mem_bounds.mp (inside (mem_insert_self ..))).2
      exact ⟨_,good.union extra,insert_subset
        (mem_union_right _ (mem_union_right _ (mem_insert_self ..))) (large.trans subset_union_left)⟩
  obtain ⟨z,ok,inc⟩ := cover _ (Finset.Subset.refl _)
  rw [Finset.Subset.antisymm inc ok.le_bounds]
  exact ok

theorem Slice.route (ht : Slice v.net v.seen x a t) (inc : s ⊆ t) (cs : v.net.dag.Closed s)
    (start : s.Nonempty → (v.net.materialize s).Member x) :
    Route v.net v.seen x s t ↔ Route v.net v.seen x s (s ∪ v.net.dag.atEvent a) := by
  have base := ht.restrict (union_subset inc (v.net.dag.event_subset ht.closed ht.mem))
    (closed_union cs (v.net.dag.event_closed a)) (mem_union_right _ (mem_insert_self ..))
  by_cases before : s ⊆ v.net.dag.past a
  · rw [route_iff_needed ht.sub cs ht.closed ht.live ht.mem ht.add ht.last before,
      route_iff_needed base.sub cs base.closed base.live base.mem base.add base.last before]
  exact iff_of_true (fill_crossed ht.sub inc cs ht.closed start ht.live ht.mem ht.last before)
    (fill_crossed base.sub subset_union_left cs base.closed start base.live base.mem base.last before)

noncomputable def permittedAt (N : Network U P) (all : View) (qs : List (Query U))
    (k : Nat) (x : U) (a : Nat) : View :=
  upper N.dag qs k x (bounds N all x a)

theorem exact_initial (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x)
    (cs : v.net.dag.Closed s) (start : s.Nonempty → (v.net.materialize s).Member x)
    (own : rotations qs v.seen x ⊆ s) :
    (∃ t, Slice v.net v.seen x a t ∧ Route v.net v.seen x s t ∧
      Permitted v.net.dag qs k x t ∧ Scan.later qs t x (Scan.lastAdd qs t x) < k) ↔
      let w := permittedAt v.net v.seen qs k x a
      s ∪ v.net.dag.atEvent a ⊆ w ∧ Route v.net v.seen x s (s ∪ v.net.dag.atEvent a) ∧
        Scan.later qs w x (Scan.lastAdd qs w x) < k := by
  let w := permittedAt v.net v.seen qs k x a
  have big := bounds_slice ha add
  have cover : w ⊆ bounds v.net v.seen x a := upper_sub
  constructor
  · rintro ⟨t,ht,rte,ok,small⟩
    have st := route_inc rte
    have tw : t ⊆ w := ok.le_upper ht.closed ht.le_bounds
    have keep : rotations qs w x ⊆ t := by
      intro i hi
      obtain ⟨mem,up⟩ := mem_rotations.mp hi
      exact st (own (mem_rotations.mpr ⟨big.sub (cover mem),up⟩))
    exact ⟨(union_subset st (v.net.dag.event_subset ht.closed ht.mem)).trans tw,
      (ht.route st cs start).mp rte,lt_of_le_of_lt (later_mono keep (lastAdd_mono tw)) small⟩
  · rintro ⟨sw,rte,small⟩
    have hw : Slice v.net v.seen x a w := big.restrict cover (upper_closed big.closed)
      (sw (mem_union_right _ (mem_insert_self ..)))
    exact ⟨w,hw,(hw.route (subset_union_left.trans sw) cs start).mpr rte,
      upper_valid big.closed,small⟩

#print axioms exact_initial
#print axioms bounds_slice
#print axioms Slice.route

section

variable {N : Network U P} {all : View}

def invitations (N : Network U P) (x : U) (t : View) : View :=
  t.filter fun i ↦ (match N.msg i with
    | .add u _ => decide (x = u)
    | _ => false) = true

theorem mem_invitations : i ∈ invitations N x t ↔ i ∈ t ∧ (N.msg i).Adds x := by
  unfold invitations
  rw [mem_filter]
  cases N.msg i <;> simp [Message.Adds]

def canReceive (N : Network U P) (x : U) (s : View) : Nat → View → Bool
  | 0, t => decide (s = t)
  | n+1, t =>
    if s = t then true
    else if ((N.materialize t).key x).isSome then
      if h : (invitations N x t).Nonempty then
        let last := (invitations N x t).max' h
        if s ⊆ N.dag.past last then canReceive N x s n (needed N x s last)
        else true
      else true
    else false

theorem route_live (rte : Route N all x s t) (diff : s ≠ t) :
    (N.materialize t).Member x := by
  cases rte with
  | refl => exact (diff rfl).elim
  | tail _ mv =>
    obtain ⟨_,_,_,_,_,_,live,_⟩ := mv
    exact live

theorem canReceive_iff (cs : v.net.dag.Closed s)
    (start : s.Nonempty → (v.net.materialize s).Member x)
    (sub : t ⊆ v.seen) (ct : v.net.dag.Closed t) (inc : s ⊆ t)
    (fuel : Nat) (enough : t.card ≤ fuel) :
    canReceive v.net x s fuel t = true ↔ Route v.net v.seen x s t := by
  induction fuel generalizing t with
  | zero =>
    have et := card_eq_zero.mp (Nat.eq_zero_of_le_zero enough)
    have eq : s = t := Finset.Subset.antisymm inc (by rw [et]; exact empty_subset _)
    rw [eq,canReceive,decide_eq_true_eq]
    exact iff_of_true rfl .refl
  | succ fuel ih =>
    rw [canReceive]
    by_cases eq : s = t
    · rw [ite_eq_left eq,eq]
      exact iff_of_true rfl .refl
    rw [ite_eq_right eq]
    by_cases on : ((v.net.materialize t).key x).isSome = true
    · rw [ite_eq_left on]
      have active : (v.net.materialize t).Member x := Option.isSome_iff_exists.mp on
      by_cases nonempty : (invitations v.net x t).Nonempty
      · rw [dite_eq_left nonempty]
        let a := (invitations v.net x t).max' nonempty
        have top : a ∈ invitations v.net x t := Finset.max'_mem _ _
        obtain ⟨ha,add⟩ := mem_invitations.mp top
        have last (i) (hi : i ∈ t) (inv : (v.net.msg i).Adds x) : i ≤ a :=
          Finset.le_max' _ _ (mem_invitations.mpr ⟨hi,inv⟩)
        by_cases before : s ⊆ v.net.dag.past a
        · have smaller : needed v.net x s a ⊂ t := ⟨(needed_sub before).trans (ct _ ha),
            fun h ↦ v.net.dag.not_past _ (needed_sub before (h ha))⟩
          have bound := Nat.le_of_lt_succ ((card_lt_card smaller).trans_le enough)
          rw [route_iff_needed sub cs ct active ha add last before,ite_eq_left before]
          exact ih (smaller.1.trans sub) (needed_closed cs) subset_union_left bound
        rw [ite_eq_right before]
        exact iff_of_true rfl (fill_crossed sub inc cs ct start active ha last before)
      rw [dite_eq_right nonempty]
      refine iff_of_true rfl (fill sub inc cs ct ?_)
      exact fun _ _ h cl ↦ project_all sub active h cl
        (fun _ hi inv ↦ (nonempty ⟨_,mem_invitations.mpr ⟨hi,inv⟩⟩).elim)
    rw [ite_eq_right on]
    exact iff_of_false Bool.false_ne_true
      (fun rte ↦ on (Option.isSome_iff_exists.mpr (route_live rte eq)))

end

#print axioms canReceive_iff

theorem frozen_test {w : BeeKEM.Sample U P} (ext : Extends v w) (ha : a ∈ v.seen)
    (hs : s ⊆ v.seen) (cs : v.net.dag.Closed s)
    (start : s.Nonempty → (v.net.materialize s).Member x)
    (ht : Slice w.net w.seen x a t) (inc : s ⊆ t) :
    Route w.net w.seen x s t ↔
      canReceive v.net x s v.seen.card (s ∪ v.net.dag.atEvent a) = true := by
  have stable := ext.unchanged ⟨_,ha⟩
  have same : w.net.dag.atEvent a = v.net.dag.atEvent a := by
    rw [DAG.atEvent,DAG.atEvent,ext.past a ha]
  have base := union_subset hs (v.net.dag.event_subset v.closed ha)
  have active : s.Nonempty → (w.net.materialize s).Member x := by
    rw [(stable.restrict hs).materialize]
    exact start
  rw [ht.route inc (stable.closed cs hs) active,same,canReceive_iff cs start base
    (closed_union cs (v.net.dag.event_closed a)) subset_union_left _ (card_le_card base)]
  refine ⟨?_,fun r ↦ route_extends r ext⟩
  intro r
  have res := frozen ext hs r (fun i hi _ ↦ base hi)
  rw [inter_eq_left.mpr base] at res
  exact res

theorem checked_initial (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x)
    (hs : s ⊆ v.seen) (cs : v.net.dag.Closed s)
    (start : s.Nonempty → (v.net.materialize s).Member x)
    (own : rotations qs v.seen x ⊆ s) :
    (∃ t, Slice v.net v.seen x a t ∧ Route v.net v.seen x s t ∧
      Permitted v.net.dag qs k x t ∧ Scan.later qs t x (Scan.lastAdd qs t x) < k) ↔
      let w := permittedAt v.net v.seen qs k x a
      s ∪ v.net.dag.atEvent a ⊆ w ∧
      canReceive v.net x s v.seen.card (s ∪ v.net.dag.atEvent a) = true ∧
      Scan.later qs w x (Scan.lastAdd qs w x) < k := by
  have base := union_subset hs (v.net.dag.event_subset v.closed ha)
  rw [exact_initial ha add cs start own]
  dsimp only
  rw [canReceive_iff cs start base (closed_union cs (v.net.dag.event_closed a))
    subset_union_left _ (card_le_card base)]

#print axioms frozen_test
#print axioms checked_initial

theorem Slice.count (ht : Slice v.net v.seen x a t) (log : Roster.Aligned v v.net.dag qs)
    (own : rotations qs v.seen x ⊆ t) :
    Scan.later qs t x (Scan.lastAdd qs t x) = Scan.later qs v.seen x a := by
  have last : Scan.lastAdd qs t x = a := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) ?_)
    · intro i hi
      obtain ⟨mem,add⟩ := Scan.mem_added.mp hi
      exact ht.last _ mem ((log.add_iff (ht.sub mem)).mp add)
    exact Scan.mem_added.mpr ⟨ht.mem,(log.add_iff (ht.sub ht.mem)).mpr ht.add⟩
  have eq : rotations qs t x = rotations qs v.seen x := by
    ext j
    rw [mem_rotations,mem_rotations]
    exact ⟨fun h ↦ ⟨ht.sub h.1,h.2⟩,fun h ↦ ⟨own (mem_rotations.mpr h),h.2⟩⟩
  rw [last,Scan.later_eq,Scan.later_eq,eq]

theorem public_window {w : BeeKEM.Sample U P} (ext : Extends v w)
    (log : Roster.Aligned w w.net.dag qs) (ha : a ∈ v.seen) (add : (v.net.msg a).Adds x)
    (cs : w.net.dag.Closed s)
    (start : s.Nonempty → (w.net.materialize s).Member x)
    (own : rotations qs w.seen x ⊆ s) :
    (∃ t, Slice w.net w.seen x a t ∧ Route w.net w.seen x s t ∧
      Permitted w.net.dag qs k x t ∧ Scan.later qs t x (Scan.lastAdd qs t x) < k) ↔
      s ∪ w.net.dag.atEvent a ⊆ permittedAt w.net w.seen qs k x a ∧
      (¬ s ⊆ v.net.dag.past a ∨
        canReceive v.net x s v.seen.card (s ∪ v.net.dag.atEvent a) = true) ∧
      Scan.later qs w.seen x a < k := by
  obtain ⟨seen,same⟩ := ext.retained _ ha
  have newAdd : (w.net.msg a).Adds x := by rw [same]; exact add
  have old_start (before : s ⊆ v.net.dag.past a) :
      s ⊆ v.seen ∧ v.net.dag.Closed s ∧ (s.Nonempty → (v.net.materialize s).Member x) := by
    have inside := before.trans (v.closed _ ha)
    have same := ext.unchanged ⟨_,ha⟩
    refine ⟨inside,?_,?_⟩
    · intro i hi
      rw [← same.past _ (inside hi)]
      exact cs _ hi
    · rw [← (same.restrict inside).materialize]
      exact start
  constructor
  · rintro ⟨t,ht,rte,ok,small⟩
    have st := route_inc rte
    have inc := (union_subset st (w.net.dag.event_subset ht.closed ht.mem)).trans
      (ok.le_upper ht.closed ht.le_bounds)
    rw [ht.count log (own.trans st)] at small
    refine ⟨inc,or_iff_not_imp_left.mpr ?_,small⟩
    intro nn
    obtain ⟨inside,cl,live⟩ := old_start (not_not.mp nn)
    exact (frozen_test ext ha inside cl live ht st).mp rte
  · rintro ⟨inc,test,small⟩
    let z := permittedAt w.net w.seen qs k x a
    have sz : s ⊆ z := subset_union_left.trans inc
    have big := bounds_slice seen newAdd
    have hz : Slice w.net w.seen x a z := big.restrict upper_sub (upper_closed big.closed)
      (inc (mem_union_right _ (mem_insert_self ..)))
    refine ⟨z,hz,?_,upper_valid big.closed,by rwa [hz.count log (own.trans sz)]⟩
    by_cases before : s ⊆ v.net.dag.past a
    · obtain ⟨inside,cl,live⟩ := old_start before
      exact (frozen_test ext ha inside cl live hz sz).mpr (test.resolve_left (not_not.mpr before))
    have crossed : ¬ s ⊆ w.net.dag.past a := by rw [ext.past a ha]; exact before
    exact fill_crossed hz.sub sz cs hz.closed start hz.live hz.mem hz.last crossed

#print axioms public_window

section

variable {g : DAG} {c u h o : Nat}

theorem no_fsu (ct : g.Closed t) (mem : o ∈ t) (old : a ≤ c)
    (small : Scan.later qs t x a < k) : ¬ FSU g k qs c x o := by
  rintro ⟨pos,f,chain,first,last⟩
  have many := chain.many_after ct mem pos last first
  rw [Scan.later_eq] at small
  exact small.not_ge (many.trans (card_le_card (fun _ hi ↦
    mem_filter.mpr ⟨(mem_filter.mp hi).1,old.trans_lt (mem_filter.mp hi).2⟩)))

theorem missing_target (ct : g.Closed t) (good : Permitted g qs k x t) (ask : Asked qs c)
    (up : IsUpdate qs c) (old : a ≤ c) (small : Scan.later qs t x a < k) : c ∉ t := by
  intro seen
  obtain ⟨y,n,ch⟩ := ask
  obtain ⟨o,ho,prior⟩ := ctou_covers (g := g) seen up
  rcases good _ _ _ ch _ ho with after | priorPCS | together
  · exact no_fsu ct (ctou_seen ho).1 old small after
  · exact g.not_past c (before_of_at_before prior priorPCS.before)
  exact (mem_insert.mp prior).elim together.concurrent.1 together.concurrent.2.1

theorem later_head (ct : g.Closed t) (good : Permitted g qs k x t) (ask : Asked qs c)
    (up : IsUpdate qs c) (old : a ∈ g.atEvent c) (small : Scan.later qs t x a < k)
    (prior : u ∈ g.atEvent a) (update : IsUpdate qs u) (off : ¬ PCS g qs c x u)
    (top : Head g t h) (cover : a ∈ g.atEvent h) :
    a ∈ g.past h ∧ Concurrent g c h ∧
      ∃ o, LatestAt g qs t h o ∧ u ∈ g.past o ∧ CFS g k qs c x o := by
  have le : a ≤ c := (mem_insert.mp old).elim Eq.le fun e ↦ (g.ranked e).le
  have missing := missing_target ct good ask up le small
  have uh := g.event_subset (g.event_closed h) cover prior
  obtain ⟨o,ho,earlier,latest⟩ := exists_latestAt top (g.event_subset ct top.1 uh) uh update
  obtain ⟨y,n,ch⟩ := ask
  have strong : CFS g k qs c x o := by
    rcases good _ _ _ ch _ ho with after | pcs | concurrent
    · exact (no_fsu ct (ctou_seen ho).1 le small after).elim
    · obtain ⟨i,rot,oi,ic⟩ := pcs
      exact (off ⟨i,rot,before_of_at_before earlier oi,ic⟩).elim
    exact concurrent
  have oc : o ∉ g.atEvent c := fun mem ↦ (mem_insert.mp mem).elim
    strong.concurrent.1.symm strong.concurrent.2.2
  have hc : h ∉ g.atEvent c := fun mem ↦
    oc (g.event_subset (g.event_closed c) mem latest.2.1)
  have older := (mem_insert.mp earlier).resolve_left fun eq ↦
    oc (eq ▸ g.event_subset (g.event_closed c) old prior)
  exact ⟨(mem_insert.mp cover).resolve_left (fun eq ↦ hc (eq ▸ old)),
    ⟨fun eq ↦ missing (eq.symm ▸ top.1),fun e ↦ missing (ct _ top.1 e),
      fun e ↦ hc (mem_insert_of_mem e)⟩,o,latest,older,strong⟩

theorem separate_move {N : Network U P} {all : View}
    (rte : Route N all x p t) (last : ∀ j ∈ t, (N.msg j).Adds x → j ≤ a)
    (ha : a ∈ N.dag.past h) (new : h ∉ p) (endAt : h ∈ t) :
    ∃ q, Route N all x p q ∧ a ∈ q ∧ h ∉ q ∧ N.dag.past h ⊆ q ∧
      Move N all x q (q ∪ N.dag.atEvent h) ∧ Route N all x (q ∪ N.dag.atEvent h) t := by
  induction rte with
  | refl => exact (new endAt).elim
  | @tail s t first mv ih =>
    by_cases prior : h ∈ s
    · obtain ⟨q,init,seen,fresh,allIn,stepH,rest⟩ :=
        ih (fun _ hi ↦ last _ (mv.inc hi)) prior
      exact ⟨q,init,seen,fresh,allIn,stepH,rest.tail mv⟩
    have one := mv
    obtain ⟨_,_,d,_,fresh,rfl,_,ok⟩ := mv
    have dh := (mem_union.mp endAt).resolve_left prior
    have le : h ≤ d := (mem_insert.mp dh).elim Eq.le fun e ↦ (N.dag.ranked e).le
    have ready := ok.resolve_right (fun add ↦ (N.dag.ranked ha).not_ge
      (le.trans (last _ (mem_union_right _ (mem_insert_self ..)) add.1)))
    obtain rfl := (mem_insert.mp dh).resolve_right fun bound ↦ prior (ready bound)
    exact ⟨_,first,ready ha,fresh,ready,one,.refl⟩

end

#print axioms later_head
#print axioms separate_move

section

variable {g : DAG} {c u h o : Nat}

theorem already_in_inbox {N : Network U P} {all : View}
    (mv : Move N all x s t) (last : ∀ j ∈ t, (N.msg j).Adds x → j ≤ a)
    (ct : N.dag.Closed t) (good : Permitted N.dag qs k x t)
    (ask : Asked qs c) (up : IsUpdate qs c) (old : a ∈ N.dag.atEvent c)
    (small : Scan.later qs t x a < k) (seen : a ∈ t)
    (prior : u ∈ N.dag.atEvent a) (update : IsUpdate qs u)
    (off : ¬ PCS N.dag qs c x u) : a ∈ s := by
  obtain ⟨d,top,cover⟩ := some_head seen N.dag
  obtain ⟨before,_,_⟩ := later_head ct good ask up old small prior update off top cover
  obtain ⟨_,closed,i,_,_,rfl,_,ready⟩ := mv
  rcases mem_union.mp top.1 with inside | merged
  · exact closed _ inside before
  obtain rfl := (mem_insert.mp merged).resolve_right
    (top.2 _ (mem_union_right _ (mem_insert_self ..)))
  have past := ready.resolve_right (fun invite ↦ (N.dag.ranked before).not_ge
    (last _ top.1 invite.1))
  exact past before

variable {m : Nat} {vqs : List (Query (User m))} {z : User m} {r : Nat}

theorem contains_first (entry : EntryLog g vqs) (domain : Positive g t)
    (ok : CFS g k vqs c z o) (ho : o ∈ t)
    (hr : r ∈ t) (rot : Query.update z r ∈ vqs)
    (few : ((rotations vqs t z \ rotations vqs (g.atEvent c) z).filter (· < r)).card < k) :
    r ∈ g.atEvent o := by
  by_contra miss
  obtain ⟨pos,f,chain,last,first,_⟩ := ok
  have sub : Finset.univ.image f ⊆
      (rotations vqs t z \ rotations vqs (g.atEvent c) z).filter (· < r) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have jo := chain.before_end pos last j
    have mem := g.event_subset domain.closed ho jo
    have jr := (entry.ordered z _ _ (domain.pos _ mem) (domain.pos _ hr)
      (chain.present _) rot).resolve_right fun h ↦ miss (g.event_subset (g.event_closed o) jo h)
    have strict := (mem_insert.mp jr).resolve_left fun eq ↦ miss (eq ▸ jo)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_rotations.mpr ⟨mem,chain.present _⟩,?_⟩,
      g.ranked strict⟩
    intro fromC
    have inC := (mem_rotations.mp fromC).1
    have bad : f ⟨0,pos⟩ ∈ g.atEvent c := by
      rcases (show (⟨0,pos⟩ : Fin k) ≤ j from Nat.zero_le _).eq_or_lt with eq|lt
      · rwa [eq]
      exact g.event_closed c _ inC (chain.ordered lt)
    exact (mem_insert.mp bad).elim first.1.symm first.2.2
  apply few.not_ge
  simpa [Finset.card_image_of_injective _ chain.strictMono.injective] using card_le_card sub

end

#print axioms already_in_inbox
#print axioms contains_first

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.LateWindow
