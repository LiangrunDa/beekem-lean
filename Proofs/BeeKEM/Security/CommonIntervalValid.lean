module

public import Proofs.BeeKEM.Security.CommonMenu
public import Proofs.BeeKEM.Security.IntervalRecovery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

variable {m q k : Nat} {use : Access m} {qs : List (Query (User m))}
  {t : Transcript (User m)} {lo hi i : Slot q} {x : User m} {omitUser : Option (User m)}

structure Latest (use : Access m) (qs : List (Query (User m))) (hi : Slot q) : Prop where
  hit : Targets use qs hi
  last : ∀ i : Slot q, Targets use qs i → i ≤ hi

def After (use : Access m) (qs : List (Query (User m))) (lo : Slot q) : Prop :=
  ∀ i : Slot q, Targets use qs i → lo ≤ i

theorem Latest.asked (top : Latest use qs hi) : Timing.Asked qs (hi.val+1) := by
  obtain ⟨a, c, _, ask⟩ := top.hit.1
  exact ⟨a, c, ask⟩

theorem Latest.unique (top : Latest use qs hi) (other : Latest use qs i) : hi = i :=
  le_antisymm (other.last _ top.hit) (top.last _ other.hit)

theorem exists_latest (hit : ∃ i : Slot q, Targets use qs i) :
    ∃ hi : Slot q, Latest use qs hi := by
  let targets := Finset.univ.filter fun i : Slot q ↦ target use qs i
  have mem (i : Slot q) : i ∈ targets ↔ Targets use qs i := by
    simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and, target_iff]
  obtain ⟨i, hi⟩ := hit
  have nonempty : targets.Nonempty := ⟨i, (mem i).mpr hi⟩
  exact ⟨targets.max' nonempty, (mem _).mp (targets.max'_mem nonempty),
    fun j hj ↦ targets.le_max' _ ((mem j).mpr hj)⟩

theorem valid_of_interval (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (after : After use t.log lo)
    (rows : Select.Interval.Replaced t.dag t.log lo hi)
    (leaf : ∀ b, some b = omitUser → Select.Interval.Retired t.dag t.log lo hi b)
    (init : ∀ b, some b ≠ omitUser → Archive.InitialGone t.log k (hi.val+1) b)
    (later : Archive.OutsideOrLast t.dag t.log k lo.val (hi.val+1)) :
    ValidMask use k t (Select.Interval.mask omitUser lo hi) := by
  have start := after _ top.hit
  refine ⟨fun i target ↦ (Select.Interval.row_iff start).mpr
    ⟨after _ target, top.last _ target⟩, (Select.Interval.required start rows leaf).rostered, ?_⟩
  exact (Select.Interval.timed start init later).outsideWallet log safe top.asked top.hit.2

theorem valid_of_recovery (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (after : After use t.log lo)
    (recover : Select.Interval.Recovery t.dag t.log lo hi x) :
    ValidMask use k t (Select.Interval.mask (some x) lo hi) := by
  apply valid_of_interval log safe top after recover.rows _ _ recover.later
  · intro b eq
    rw [Option.some.inj eq]
    exact recover.leaf
  · exact fun b ne ↦ recover.initial b (fun eq ↦ ne (congrArg some eq))

theorem valid_of_shared (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi)
    (recover : ∀ i, Targets use t.log i → Select.Interval.Recovery t.dag t.log lo i x) :
    ValidMask use k t (Select.Interval.mask (some x) lo hi) :=
  valid_of_recovery log safe top (fun i hit ↦ (recover i hit).ordered) (recover _ top.hit)

theorem valid_of_late (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (late : Select.Interval.Late t.log (hi.val+1)) :
    ValidMask use k t (Select.Interval.mask none 0 hi) := by
  refine valid_of_interval log safe top (fun _ _ ↦ Fin.zero_le _) ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ j lt
    exact ((Fin.zero_le j).not_gt lt).elim
  · simp
  · intro b _ s leak
    have got := late b s leak
    exact ⟨_, got.2, .inl ⟨le_rfl, got.1⟩⟩
  · intro b s leak missing
    exact (missing (late b s leak).1).elim

def blank (m q : Nat) : Mask m q := ⟨fun _ ↦ false, fun _ ↦ false⟩

theorem valid_of_empty (none : ¬ ∃ i : Slot q, Targets use t.log i) :
    ValidMask use k t (blank m q) := by
  refine ⟨fun i hi ↦ (none ⟨i, hi⟩).elim, ?_, ?_⟩
  · intro _ active; contradiction
  · intro _ _ _
    exact ⟨fun h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
