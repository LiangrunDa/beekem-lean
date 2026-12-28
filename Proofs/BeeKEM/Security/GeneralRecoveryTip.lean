module

public import Proofs.BeeKEM.Security.GeneralRecoveryBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Timing

variable {m q r c j k : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q}

namespace Scan

def rotationPrefix (qs : List (Query (User m))) (x : User m) (s : View) (r : Nat) : View :=
  s.filter fun i ↦ (x,i) ∈ updates qs ∧ i ≤ r

theorem mem_rotationPrefix : j ∈ rotationPrefix qs x s r ↔
    j ∈ s ∧ Query.update x j ∈ qs ∧ j ≤ r := by
  rw [rotationPrefix, Finset.mem_filter, mem_updates]

theorem prefix_last (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (used : (rotationPrefix qs x s r).Nonempty) :
    ∀ e ∈ s, Query.update x e ∈ qs → e ≤ r →
      e ∈ g.atEvent ((rotationPrefix qs x s r).max' used) := by
  obtain ⟨mem, up, _⟩ := mem_rotationPrefix.mp ((rotationPrefix qs x s r).max'_mem used)
  have positive := log.positive x s leak
  have domain := log.toActual.event (positive _ mem) ⟨x, up⟩
  exact fun _ seen rot le ↦ log.prefix domain (Finset.mem_insert_self ..) up
    (positive _ seen) rot ((rotationPrefix qs x s r).le_max' _ (mem_rotationPrefix.mpr
      ⟨seen, rot, le⟩))

def seenByUpdate (g : DAG) (qs : List (Query (User m))) (s : View) (c : Nat) : Bool :=
  decide (∃ d ∈ s, d ∈ updateIds qs ∧ c ∈ g.atEvent d)

theorem seenByUpdate_iff : seenByUpdate g qs s c = true ↔ SeenByUpdate g qs s c := by
  simp only [seenByUpdate, decide_eq_true_eq, mem_updateIds, SeenByUpdate]

def separate (g : DAG) (qs : List (Query (User m))) (s : View) (c : Nat) : Bool :=
  decide (∃ d ∈ s, d ∈ updateIds qs ∧ d ∉ g.past c)

theorem separate_iff : separate g qs s c = true ↔ ¬ Early g qs c s := by
  simp only [separate, decide_eq_true_eq, mem_updateIds, Early, not_forall, exists_prop]

def tipJudge (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (r c : Nat) :
    Bool :=
  let rows := rotationPrefix qs x s r
  if used : rows.Nonempty then
    let t := rows.max' used
    (seenByUpdate g qs s c && decide (c ∉ g.past t)) ||
      (separate g qs s c && decide (t ∈ g.atEvent c))
  else separate g qs s c

theorem tipJudge_iff (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs) :
    tipJudge g qs x s r c = true ↔ Branch g qs x s r c := by
  simp only [tipJudge]
  split
  · rename_i used
    have covers := prefix_last log leak used
    obtain ⟨mem, up, le⟩ := mem_rotationPrefix.mp ((rotationPrefix qs x s r).max'_mem used)
    simp only [Bool.or_eq_true, Bool.and_eq_true, separate_iff, seenByUpdate_iff,
      decide_eq_true_eq, Branch]
    constructor
    · rintro (⟨seen, late⟩ | ⟨after, prior⟩)
      · exact .inl ⟨seen, fun _ old rot h past ↦
          late (before_of_before_at past (covers _ old rot h))⟩
      · exact .inr ⟨after, fun _ old rot h ↦
          g.event_subset (g.event_closed _) prior (covers _ old rot h)⟩
    · exact fun ok ↦ ok.imp (fun h ↦ ⟨h.1, h.2 _ mem up le⟩)
        (fun h ↦ ⟨h.1, h.2 _ mem up le⟩)
  · rename_i empty
    rw [separate_iff]
    exact ⟨fun late ↦ .inr ⟨late, fun _ mem up le ↦
      (empty ⟨_, mem_rotationPrefix.mpr ⟨mem, up, le⟩⟩).elim⟩, Branch.separate⟩

def atTip (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (r : Nat) : Bool :=
  decide (∃ c ∈ requested qs, tipJudge g qs x s r c = true)

theorem atTip_iff (log : EntryLog g qs) (safe : BeePred g k qs) (pos : 0 < k)
    (leak : Query.compromise x s ∈ qs) :
    atTip g qs x s r = true ↔ Suffix g qs x s r := by
  simp only [atTip, decide_eq_true_eq, mem_requested, tipJudge_iff log leak,
    suffix_iff_branch log safe pos leak]

def byTip (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (leaks qs).all fun z ↦
    !(decide (selectedIssues M qs z.1 z.2).Nonempty) ||
      atTip g qs z.1 z.2 (lastSelected M qs z.1 z.2)

theorem byTip_iff (log : EntryLog g qs) (safe : BeePred g k qs) (pos : 0 < k) :
    byTip M g qs = true ↔ BySuffix M g qs := by
  simp only [byTip, List.all_eq_true, Prod.forall, mem_leaks, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, BySuffix]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro v
  apply forall_congr'
  intro leak
  apply forall_congr'
  exact fun _ ↦ atTip_iff log safe pos leak

theorem byTip_iff_automatic (log : EntryLog g qs) (safe : BeePred g k qs) (pos : 0 < k) :
    byTip (combined q g qs) g qs = true ↔ Choose (q := q) g qs (Automatic g qs) := by
  rw [byTip_iff log safe pos, choose_iff_suffix log safe]

end Scan

theorem Lottery.clear_of_tip {t : Transcript (User m)} (log : EntryLog t.dag t.log)
    (h : Game.Accept k true t → 0 < k →
      Scan.byTip (combined q t.dag t.log) t.dag t.log = true) :
    Lottery.clear q k t = true := by
  apply Lottery.clear_iff_last.mpr
  intro good b v leak used
  by_cases pos : 0 < k
  · have support := (Scan.byTip_iff log good.1 pos).mp (h good pos)
    exact (support b v leak used).bound good.1 leak (log.closed b v leak)
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

end Proofs.BeeKEM.Security.Live.Wide.Select
