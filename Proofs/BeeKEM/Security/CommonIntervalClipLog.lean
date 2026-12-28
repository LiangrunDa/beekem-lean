module

public import Proofs.BeeKEM.Security.CommonIntervalClipGroup
public import Proofs.BeeKEM.Security.CommonIntervalReleased

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open Finset

variable {m q k d cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {key : Grouping.Labels q} {on off : Finset (Slot q)}
    {M : Mask m q} {i j : Slot q}

def SourceReady (key : Grouping.Labels q) (mark : User m → Bool) (cut : Nat)
    (t : Transcript (User m)) (on off : Finset (Slot q)) : Prop :=
  ∀ i, enabled key cut off i → ∀ x, Timing.InUse t.dag t.log i x →
    (mark x = false → Entered t.log (t.dag.past (i.val+1)) x →
      Renewed t.log (t.dag.past (i.val+1)) x) ∧
    ∀ j : Slot q, j.val+1 ∈ t.dag.past (i.val+1) → Query.update x (j.val+1) ∈ t.log →
      (cut ≤ j.val ∧ (key j ∈ on ∨ key i = key j)) ∨
        ∃ e ∈ t.dag.past (i.val+1), j.val+1 < e ∧ Query.update x e ∈ t.log

theorem SourceReady.links (sources : SourceReady key mark cut t on off)
    (log : Timing.Actual t.dag t.log) (apart : Disjoint on off)
    (selected : ∀ i, Targets use t.log i → cut ≤ i.val ∧ key i ∈ on) :
    Links key mark cut use t on off := by
  refine ⟨apart, selected, ?_, ?_⟩
  · intro r act x need
    have earlier := (sources r act x (Timing.inUse_of_initial need)).1
    obtain ⟨_, _, _, joined, notUpdated⟩ := need.1
    exact Bool.eq_true_of_not_eq_false fun old ↦ notUpdated (earlier old joined)
  · intro r act l dep
    obtain ⟨b, up, last⟩ := dep.required.latest
    have ready := (sources r act b (Timing.inUse_of_row log dep up)).2 l dep.before up
    exact ready.resolve_right fun ⟨e, seen, lt, later⟩ ↦
      lt.not_ge (last.2 e (mem_insert_of_mem seen) later)

theorem SourceReady.of_parallel
    (leaf : ∀ i, enabled key cut off i → ∀ x, Timing.InUse t.dag t.log i x →
      mark x = false → Entered t.log (t.dag.past (i.val+1)) x →
        Renewed t.log (t.dag.past (i.val+1)) x)
    (replaced : ∀ i, enabled key cut off i → ∀ x, Timing.InUse t.dag t.log i x →
      ∀ j : Slot q, j.val < cut → j.val+1 ∈ t.dag.past (i.val+1) →
        Query.update x (j.val+1) ∈ t.log →
          ∃ e ∈ t.dag.past (i.val+1), cut < e ∧ Query.update x e ∈ t.log)
    (parallel : ∀ i ∈ Pins.issued q t, enabled key cut off i →
      ∀ j ∈ Pins.issued q t, cut ≤ j.val → key j ∉ on → key i ≠ key j →
        Concurrent t.dag (i.val+1) (j.val+1)) :
    SourceReady key mark cut t on off := by
  intro i act x live
  refine ⟨leaf i act x live, fun j prior rot ↦ ?_⟩
  by_cases old : j.val < cut
  · obtain ⟨e, seen, lt, up⟩ := replaced i act x live j old prior rot
    exact .inr ⟨e, seen, Nat.lt_of_le_of_lt old lt, up⟩
  obtain ⟨a, up, _⟩ := live.2
  have later := Nat.le_of_not_gt old
  exact .inl ⟨later, or_iff_not_imp_left.mpr fun optional ↦ by_contra fun diff ↦
    (parallel i (Pins.mem_issued.mpr ⟨a, up⟩) act j
      (Pins.mem_issued.mpr ⟨x, rot⟩) later optional diff).2.2 prior⟩

def Receipts (M : Mask m q) (t : Transcript (User m)) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (M.initial x = true →
      ∃ c, Timing.Checkpoint t.log c ∧ Select.Interval.Delivered t.log c x s) ∧
    ∀ j, M.row j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      ∃ c, Timing.Checkpoint t.log c ∧ c ∈ s ∧ c ∉ t.dag.past (j.val+1)

theorem Receipts.wallet (ok : Receipts M t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : M.OutsideWallet t.log k := by
  intro x s leak
  obtain ⟨first, more⟩ := ok x s leak
  constructor
  · intro marked
    obtain ⟨_, pt, recv⟩ := first marked
    rw [← Scan.after_adds]
    exact (Interval.suffix_initial log leak pt recv).bound safe leak (log.closed _ _ leak)
  · intro j yes seen up
    obtain ⟨_, pt, recv, order⟩ := more j yes seen up
    exact (Interval.suffix_rotation log leak seen up pt recv order).bound safe leak
      (log.closed _ _ leak)

theorem Receipts.of_views
    (views : ∀ x s, Query.compromise x s ∈ t.log →
      (mark x = false ∧ Select.Interval.Before t.log (cut+1) x s) ∨
        ∃ c, Timing.Checkpoint t.log c ∧ Select.Interval.Delivered t.log c x s ∧
          ∀ i, enabled key cut off i → i.val+1 ∈ s → Query.update x (i.val+1) ∈ t.log →
            c ∉ t.dag.past (i.val+1)) :
    Receipts (upper key mark cut off) t := by
  intro x s leak
  rcases views x s leak with ⟨old, before⟩ | ⟨c, pt, recv, order⟩
  · refine ⟨fun active ↦ (Bool.false_ne_true (old.symm.trans active)).elim, ?_⟩
    exact fun j yes seen up ↦ ((before _ seen up).not_ge
      (Nat.succ_le_succ (upper_row.mp yes).1)).elim
  exact ⟨fun _ ↦ ⟨c, pt, recv⟩, fun j yes seen up ↦
    ⟨c, pt, recv.1, order j (upper_row.mp yes) seen up⟩⟩

def Schedule (key : Grouping.Labels q) (mark : User m → Bool) (cut d : Nat)
    (use : Access m) (t : Transcript (User m)) : Prop :=
  ((¬ ∃ i : Slot q, Targets use t.log i) ∧
    Receipts (restrict mark cut (Interval.blank m q)) t) ∨
    ∃ on off, (on ∪ off).card ≤ d ∧ Links key mark cut use t on off ∧
      Receipts (upper key mark cut off) t

theorem Schedule.supports (ok : Schedule key mark cut d use t)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Supports (Grouping.allUsers m key) mark cut d k use t := by
  rcases ok with ⟨none, receipt⟩ | ⟨_, _, few, links, receipts⟩
  · refine .inl (clipped_blank.mpr ⟨none, ?_⟩)
    exact fun b selected ↦ greatest_initial.mpr fun v leak ↦
      (receipt.wallet log safe b v leak).1 selected
  exact .inr (suffix_iff.mpr ⟨_, _, few, links, receipts.wallet log safe⟩)

theorem Schedule.hit (ok : Schedule key mark cut d use t)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) (T : Grid.Table (q+1) d) :
    Hit (Grid.menu (Grouping.allUsers m key) T) mark cut k use t :=
  (ok.supports log safe).hit T

theorem groups (m q d : Nat) (key : Grouping.Labels q) :
    ∃ C : Menu m q (2^d*(2*(q+1)+1)+1), ∀ mark cut k use t,
      Timing.Actual t.dag t.log → BeePred t.dag k t.log →
      Schedule key mark cut d use t → Hit C mark cut k use t := by
  rw [← Nat.one_mul (2^d*(2*(q+1)+1))]
  obtain ⟨T⟩ := Grid.exists_table (q+1) d
  exact ⟨Grid.menu (Grouping.allUsers m key) T, fun _ _ _ _ _ log safe ok ↦ ok.hit log safe T⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
