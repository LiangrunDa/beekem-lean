import Proofs.BeeKEM.Security.GeneralTimingPublished

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.Exposure

variable {m k a b c e r : Nat} {g : DAG}
  {qs front back : List (Query (User m))} {x : User m} {v s : View}

inductive Segment (k : Nat) (qs : List (Query (User m))) (x : User m) :
    Nat → Nat → Prop
  | start (s : View) (leak : Query.compromise x s ∈ qs)
      (seen : ∃ j ∈ s, IsUpdate qs j) :
      Segment k qs x (counter qs s x) (counter qs s x)
  | step {a b : Nat} (prior : Segment k qs x a b)
      (s : View) (leak : Query.compromise x s ∈ qs)
      (seen : ∃ j ∈ s, IsUpdate qs j)
      (mono : b ≤ counter qs s x) (close : counter qs s x ≤ b + k) :
      Segment k qs x a (counter qs s x)

def related (g : DAG) (k : Nat) (qs : List (Query (User m))) (x : User m) (a c : Nat) :
    Prop :=
  Checkpoint qs c ∧ a < counter qs (g.atEvent c) x + k

theorem propagate (seg : Segment k qs x a b) (log : EntryLog g qs)
    (safe : BeePred g k qs) (near : related g k qs x a c) :
    b < counter qs (g.atEvent c) x := by
  induction seg with
  | start s leak seen =>
    exact (near.1.gap log safe leak seen).resolve_right near.2.not_ge
  | step prior s leak seen mono close ih =>
    have h := ih near
    rcases near.1.gap log safe leak seen with done | late
    · exact done
    · omega

theorem strict_pcs (log : EntryLog g qs) (time : Timeline g qs) (pt : Checkpoint qs c)
    (leak : Query.compromise x s ∈ qs)
    (more : counter qs s x < counter qs (g.atEvent c) x) :
    ∀ j ∈ s, PCS g qs c x j := by
  have extra : ¬Security.rotations qs (g.atEvent c) x ⊆ Security.rotations qs s x := by
    intro sub
    rw [counter_eq, counter_eq] at more
    exact more.not_ge (Finset.card_le_card sub)
  obtain ⟨i, yes, no⟩ := Finset.not_subset.mp extra
  obtain ⟨mem, up⟩ := mem_rotations.mp yes
  have pos := (log.toActual.event pt.2.1 pt.2.2).pos i mem
  obtain ⟨left, right, r, atLeak⟩ := time.locate leak
  have soon : r ≤ i := by
    apply le_of_not_gt
    intro early
    exact no (mem_rotations.mpr ⟨(atLeak.seen_iff pos up).mpr early, up⟩)
  have later := (atLeak.recovery_view
    (atLeak.recovery_iff.mpr ⟨pos, (atLeak.after_iff pos up).mpr soon⟩)).2
  exact fun _ hj ↦ ⟨i, up, later hj, mem⟩

def rest (g : DAG) (k : Nat) (qs : List (Query (User m))) (x : User m) (a b : Nat) : Prop :=
  ∀ u n d, Query.challenge u n d ∈ qs →
    ∀ y s, Query.compromise y s ∈ qs →
      ¬(y = x ∧ counter qs s x ≤ b ∧ related g k qs x a d) →
        ∀ o ∈ ctou g qs s,
          FSU g k qs d y o ∨ PCS g qs d y o ∨ CFS g k qs d y o

theorem exact_gate (seg : Segment k qs x a b) (log : EntryLog g qs) (time : Timeline g qs) :
    BeePred g k qs ↔
      (∀ d, related g k qs x a d → b < counter qs (g.atEvent d) x) ∧
      rest g k qs x a b := by
  constructor
  · intro safe
    exact ⟨fun _ near ↦ propagate seg log safe near,
      fun u n d asked y t leak _ ↦ safe u n d asked y t leak⟩
  · rintro ⟨bound, remaining⟩ u n d asked y t leak
    by_cases hit : y = x ∧ counter qs t x ≤ b ∧ related g k qs x a d
    · obtain ⟨rfl, le, near⟩ := hit
      exact fun o ho ↦ .inr (.inl (strict_pcs log time near.1 leak
        (le.trans_lt (bound _ near)) o (ctou_seen ho).1))
    exact remaining u n d asked y t leak hit

theorem expired (log : EntryLog g qs) (vpos : Positive g v) (spos : Positive g s)
    (mem : e ∈ v) (up : Query.update x e ∈ qs)
    (late : counter qs v x + k ≤ counter qs s x) :
    k ≤ Scan.issuedAfter qs s x e := by
  rw [counter_eq, counter_eq] at late
  have h := Finset.le_card_sdiff (Security.rotations qs v x) (Security.rotations qs s x)
  apply le_trans (show k ≤ (Security.rotations qs s x \ Security.rotations qs v x).card by omega)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨yes, no⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨seen, rot⟩ := mem_rotations.mp yes
  refine Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨seen, .inr rot⟩, ?_⟩
  exact lt_of_not_ge fun le ↦ no (mem_rotations.mpr
    ⟨log.prefix vpos mem up (spos.pos i seen) rot le, rot⟩)

theorem related_of_kept (log : EntryLog g qs) (pt : Checkpoint qs c)
    (leak : Query.compromise x s ∈ qs) (old : e ∈ g.atEvent c)
    (up : Query.update x e ∈ qs) (kept : Scan.issuedAfter qs s x e < k) :
    related g k qs x (counter qs s x) c :=
  ⟨pt, lt_of_not_ge fun late ↦ kept.not_ge (expired log
    (log.toActual.event pt.2.1 pt.2.2) (log.toActual.snapshot leak) old up late)⟩

theorem after_issue (seg : Segment k qs x a b) (log : EntryLog g qs)
    (safe : BeePred g k qs) (near : related g k qs x a c)
    (atLeak : AtLeak g qs x s front back r) (before : c < r)
    (seen : ∃ j ∈ s, IsUpdate qs j) :
    b + k < counter qs s x ∧
      ∀ v : View, Positive g v → counter qs v x ≤ b →
        ∀ e ∈ v, Query.update x e ∈ qs → k ≤ Scan.issuedAfter qs s x e := by
  have first := propagate seg log safe near
  have late := atLeak.published_gap log safe near.1 before seen
  refine ⟨by omega, fun v vpos small e old up ↦ ?_⟩
  exact expired log vpos (log.toActual.snapshot atLeak.leak) old up (by omega)

theorem finish (seg : Segment k qs x a b) :
    ∃ s, Query.compromise x s ∈ qs ∧ counter qs s x = b := by
  cases seg with
  | start s leak _ => exact ⟨s, leak, rfl⟩
  | step _ s leak _ _ _ => exact ⟨s, leak, rfl⟩

def ends (k : Nat) (qs : List (Query (User m))) (x : User m) (b : Nat) : Prop :=
  ∀ s, Query.compromise x s ∈ qs → b < counter qs s x → b + k < counter qs s x

theorem maximal (seg : Segment k qs x a b) :
    ∃ z ≥ b, Segment k qs x a z ∧ ends k qs x z := by
  classical
  let n := (Scan.updateIds qs).card
  let marks := (Finset.range (n + 1)).filter (Segment k qs x a)
  have member (z : Nat) (h : Segment k qs x a z) : z ∈ marks := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), h⟩
    obtain ⟨s, _, rfl⟩ := finish h
    rw [counter_eq]
    apply Finset.card_le_card
    intro j hj
    exact Scan.mem_updateIds.mpr ⟨x, (mem_rotations.mp hj).2⟩
  have used : marks.Nonempty := ⟨b, member b seg⟩
  let z := marks.max' used
  have hit : Segment k qs x a z := (Finset.mem_filter.mp (marks.max'_mem used)).2
  refine ⟨z, marks.le_max' _ (member b seg), hit, ?_⟩
  intro t leak larger
  by_contra! close
  obtain ⟨i, hi, up⟩ := counter_pos.mp ((Nat.zero_le z).trans_lt larger)
  have next := hit.step t leak ⟨i, hi, x, up⟩ larger.le close
  exact larger.not_ge (marks.le_max' _ (member _ next))

theorem first_rank (log : EntryLog g qs) (time : Timeline g qs)
    (leak : Query.compromise x s ∈ qs) (first : firstRecovery g qs x s = some e) :
    counter qs (g.atEvent e) x = counter qs s x + 1 := by
  have recov := firstRecovery_spec first
  have ev := log.toActual.event recov.1 ⟨x, recov.2.1⟩
  obtain ⟨_, _, _, atLeak⟩ := time.locate leak
  have sub := (atLeak.recovery_view recov).2
  have eq : Security.rotations qs (g.atEvent e) x = insert e (Security.rotations qs s x) := by
    ext j
    constructor
    · intro h
      obtain ⟨here, up⟩ := mem_rotations.mp h
      by_cases inside : j ∈ s
      · exact Finset.mem_insert_of_mem (mem_rotations.mpr ⟨inside, up⟩)
      have pos := ev.pos j here
      have le := le_of_not_gt (mt (atLeak.seen_iff pos up).mpr inside)
      have later := atLeak.recovery_iff.mpr ⟨pos, (atLeak.after_iff pos up).mpr le⟩
      obtain ⟨l, found, left⟩ := later.first log
      have eq := Option.some.inj (found.symm.trans first)
      subst l
      rcases Finset.mem_insert.mp here with rfl | hj
      · exact Finset.mem_insert_self ..
      exact (g.not_past j (before_of_before_at hj left)).elim
    · intro h
      rcases Finset.mem_insert.mp h with rfl | old
      · exact mem_rotations.mpr ⟨Finset.mem_insert_self .., recov.2.1⟩
      obtain ⟨mem, up⟩ := mem_rotations.mp old
      exact mem_rotations.mpr ⟨Finset.mem_insert_of_mem (sub mem), up⟩
  have absent : e ∉ Security.rotations qs s x :=
    fun h ↦ recov.unseen (mem_rotations.mp h).1
  rw [counter_eq, counter_eq, eq, Finset.card_insert_of_notMem absent]

theorem first_in (log : EntryLog g qs) (time : Timeline g qs) (pt : Checkpoint qs c)
    (leak : Query.compromise x s ∈ qs)
    (more : counter qs s x < counter qs (g.atEvent c) x) :
    Restored g qs x s c := by
  have extra : ¬Security.rotations qs (g.atEvent c) x ⊆ Security.rotations qs s x := by
    intro sub
    rw [counter_eq, counter_eq] at more
    exact more.not_ge (Finset.card_le_card sub)
  obtain ⟨i, yes, no⟩ := Finset.not_subset.mp extra
  obtain ⟨mem, up⟩ := mem_rotations.mp yes
  have pos := (log.toActual.event pt.2.1 pt.2.2).pos i mem
  obtain ⟨left, right, r, atLeak⟩ := time.locate leak
  have soon : r ≤ i := le_of_not_gt fun early ↦
    no (mem_rotations.mpr ⟨(atLeak.seen_iff pos up).mpr early, up⟩)
  exact (atLeak.restored_iff log).mpr ⟨i, mem, pos, (atLeak.after_iff pos up).mpr soon⟩

theorem shared_row (seg : Segment k qs x a b) (last : ends k qs x b)
    (log : EntryLog g qs) (time : Timeline g qs) (safe : BeePred g k qs)
    (near : related g k qs x a c) :
    ∃ i, 0 < i ∧ Query.update x i ∈ qs ∧ counter qs (g.atEvent i) x = b + 1 ∧
      (∀ d, related g k qs x a d → i ∈ g.atEvent d) ∧
      (∀ t, Query.compromise x t ∈ qs → counter qs t x ≤ b → t ⊆ g.past i) ∧
      (∀ t, Query.compromise x t ∈ qs → i ∈ t → k ≤ Scan.issuedAfter qs t x i) := by
  obtain ⟨s, leak, rfl⟩ := finish seg
  obtain ⟨i, found, _⟩ := first_in log time near.1 leak (propagate seg log safe near)
  have recov := firstRecovery_spec found
  have ev := log.toActual.event recov.1 ⟨x, recov.2.1⟩
  have rank := first_rank log time leak found
  have past (t : View) (seen : Query.compromise x t ∈ qs)
      (small : counter qs t x ≤ counter qs s x) : t ⊆ g.past i := by
    have sub := (log.prefix_iff (x := x) (log.toActual.snapshot seen)
      (log.toActual.snapshot leak)).mpr small
    have absent : i ∉ t := fun mem ↦ recov.unseen (mem_rotations.mp
      (sub (mem_rotations.mpr ⟨mem, recov.2.1⟩))).1
    obtain ⟨_, _, _, cut⟩ := time.locate seen
    have le := le_of_not_gt (mt (cut.seen_iff recov.1 recov.2.1).mpr absent)
    have h := cut.recovery_iff.mpr ⟨recov.1, (cut.after_iff recov.1 recov.2.1).mpr le⟩
    exact (cut.recovery_view h).2
  refine ⟨i, recov.1, recov.2.1, rank, ?_, past, ?_⟩
  · intro d hd
    obtain ⟨j, found', here⟩ := first_in log time hd.1 leak (propagate seg log safe hd)
    exact (Option.some.inj (found.symm.trans found')).symm ▸ here
  · intro t seen mem
    have more : counter qs s x < counter qs t x :=
      lt_of_not_ge fun le ↦ g.not_past i (past t seen le mem)
    have late := last t seen more
    exact expired log ev (log.toActual.snapshot seen) (Finset.mem_insert_self ..) recov.2.1
      (by omega)

theorem repeat_known {left right : List (Query (User m))} {u : Nat}
    (earlier : AtLeak g qs x v left right u)
    (later : AtLeak g qs x s front back r)
    (order : Query.compromise x v ∈ front)
    (pos : 0 < e) (up : Query.update x e ∈ qs)
    (issued : Query.update x e ∈ left) (kept : Scan.issuedAfter qs s x e < k) :
    e ∈ v ∧ Scan.issuedAfter qs v x e < k := by
  have sub := later.previous v order
  refine ⟨(earlier.seen_iff pos up).mpr ((earlier.sent_iff pos up).mp issued), ?_⟩
  refine lt_of_le_of_lt (Finset.card_le_card ?_) kept
  intro j hit
  obtain ⟨reg, lt⟩ := Finset.mem_filter.mp hit
  obtain ⟨old, event⟩ := Scan.mem_personalEvents.mp reg
  exact Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨sub old, event⟩, lt⟩

theorem precedes (time : Timeline g qs) (log : EntryLog g qs) (pt : Checkpoint qs c)
    (cut : AtLeak g qs x s front back r)
    (small : counter qs s x < counter qs (g.atEvent c) x) :
    IsUpdate back c ∧ Asked back c :=
  cut.restored_later (first_in log time pt cut.leak small) pt

theorem target_band (time : Timeline g qs) (log : EntryLog g qs) (safe : BeePred g k qs)
    (pt : Checkpoint qs c)
    (bound : ∀ v l w p, AtLeak g qs x v l w p → IsUpdate w c →
      counter qs v x < counter qs (g.atEvent c) x → counter qs v x ≤ b)
    (old : e ∈ g.atEvent c) (up : Query.update x e ∈ qs)
    (high : b < counter qs (g.atEvent e) x) :
    ∀ t, Query.compromise x t ∈ qs → e ∈ t → k ≤ Scan.issuedAfter qs t x e := by
  intro t leak seen
  have ev := log.toActual.event pt.2.1 pt.2.2
  have pos := ev.pos e old
  have row := log.toActual.event pos ⟨x, up⟩
  have view := log.toActual.snapshot leak
  rcases pt.gap log safe leak ⟨e, seen, x, up⟩ with earlier | late
  · obtain ⟨l, w, p, cut⟩ := time.locate leak
    have small := bound t l w p cut (precedes time log pt cut earlier).1 earlier
    have sub := g.event_subset view.closed seen
    have le : counter qs (g.atEvent e) x ≤ counter qs t x := by
      apply (log.prefix_iff row view).mp
      intro i hi
      obtain ⟨mem, rot⟩ := mem_rotations.mp hi
      exact mem_rotations.mpr ⟨sub mem, rot⟩
    exact (high.not_ge (le.trans small)).elim
  · exact expired log ev view old up late

#print axioms target_band
#print axioms repeat_known
#print axioms maximal
#print axioms shared_row
#print axioms exact_gate
#print axioms related_of_kept
#print axioms after_issue

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.Exposure
