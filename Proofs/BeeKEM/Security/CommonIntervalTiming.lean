module

public import Proofs.BeeKEM.Security.CommonIntervalConcurrent
public import Proofs.BeeKEM.Security.CommonIntervalFlexible
public import Proofs.BeeKEM.Security.GeneralTimingDuties

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

variable {m q k c : Nat} {t : Transcript (User m)} {use : Access m}
  {x : User m} {i j : Slot q} {w : Finset (Slot q)}

theorem Targets.checkpoint (hit : Targets use t.log i) : Timing.Checkpoint t.log (i.val+1) := by
  obtain ⟨⟨a, ctr, _, asked⟩, up⟩ := hit
  exact ⟨⟨a, ctr, asked⟩, Nat.succ_pos _, up⟩

theorem clear_iff_duties (log : Timing.RealLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (pos : 0 < k) : clear q use k t = true ↔
      ∀ i : Slot q, Targets use t.log i → Timing.Duties t.dag t.log k i := by
  rw [clear, Scan.outsideWallet_iff, least_wallet_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun hit ↦ (Timing.duties_iff log safe pos
    (Targets.checkpoint hit)).symm

theorem clear_iff_review (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    clear q use k t = true ↔
      ∀ i : Slot q, Targets use t.log i → Timing.Review t.dag t.log k i := by
  rw [clear_iff_each]
  exact forall_congr' fun _ ↦ forall_congr' fun hit ↦ (Timing.review_iff log safe
    (Targets.checkpoint hit)).symm

theorem clear_of_selective (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (review : ∀ i : Slot q, Targets use t.log i → Timing.Selective t.dag t.log i) :
    clear q use k t = true :=
  clear_iff_each.mpr fun i hit ↦ (review i hit).clear log safe (Targets.checkpoint hit)

theorem clear_of_critical (ok : clear q use (Scan.critical t.dag t.log) t = true)
    (safe : BeePred t.dag k t.log) : clear q use k t = true :=
  Scan.outsideWallet_iff.mpr (Scan.critical_uniform (Scan.outsideWallet_iff.mp ok) _ safe)

theorem critical_iff_all (log : Timing.EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    clear q use (Scan.critical t.dag t.log) t = true ↔
      ∀ r, BeePred t.dag r t.log → clear q use r t = true :=
  ⟨fun ok _ valid ↦ clear_of_critical ok valid,
    fun ok ↦ ok _ (Scan.critical_safe log safe)⟩

def Received (t : Transcript (User m)) (i : Slot q) : Prop :=
  ∀ b s, Query.compromise b s ∈ t.log →
    ∃ d, Timing.Checkpoint t.log d ∧ Select.Interval.Delivered t.log d b s ∧
      d ∉ t.dag.past (i.val+1)

theorem Received.suffix (ok : Received t i) (log : Timing.Actual t.dag t.log) :
    Timing.BySuffix (rosterLeast t.dag t.log i) t.dag t.log := by
  intro b v leak used
  obtain ⟨d, pt, recv, after⟩ := ok b v leak
  rcases Scan.mem_selectedIssues.mp (Scan.lastSelected_mem used) with
    ⟨_, eq⟩ | ⟨j, marked, seen, up, eq⟩
  · rw [eq]
    exact Interval.suffix_initial log leak pt recv
  · rw [eq]
    exact Interval.suffix_rotation log leak seen up pt recv.1 fun prior ↦
      after (before_of_before_at prior (rosterLeast_row.mp marked).in_view)

theorem Received.wallet (ok : Received t i) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : Scan.walletClear t.dag t.log k i = true :=
  Scan.outsideWallet_iff.mpr ((ok.suffix log).uniform log k safe)

theorem Received.initial (ok : Received t i) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) (b : User m) : (greatest q k t).initial b = true := by
  apply greatest_initial.mpr
  intro v leak
  obtain ⟨_, pt, recv, _⟩ := ok b v leak
  rw [← Scan.after_adds]
  exact (Interval.suffix_initial log leak pt recv).bound safe leak (log.closed b v leak)

theorem Received.of_late (pt : Timing.Checkpoint t.log c)
    (late : Select.Interval.Late t.log c) (order : c ∉ t.dag.past (i.val+1)) : Received t i :=
  fun b v leak ↦ ⟨c, pt, late b v leak, order⟩

theorem clear_of_received (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (ok : ∀ i : Slot q, Targets use t.log i → Received t i) : clear q use k t = true :=
  clear_iff_each.mpr fun i hit ↦ (ok i hit).wallet log safe

theorem parallel_of_received (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (pair : Pins.Parallel t.dag w) (published : ∀ i ∈ w, IsUpdate t.log (i.val+1))
    (outside : ∀ i ∈ w, ∀ j : Slot q, Targets use t.log j →
      i.val+1 ∉ t.dag.atEvent (j.val+1))
    (ok : ∀ i : Slot q, Targets use t.log i ∨ i ∈ w → Received t i) :
    Pins.requiredBits q use k t + w.card ≤ (Pins.touched q t.log).card :=
  Pins.parallel_after (clear_of_received log safe (fun i hit ↦ ok i (.inl hit))) pair
    published outside (fun i mem ↦ (ok i (.inr mem)).wallet log safe)

theorem parallel_of_late (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (pair : Pins.Parallel t.dag w) (published : ∀ i ∈ w, IsUpdate t.log (i.val+1))
    (outside : ∀ i ∈ w, ∀ j : Slot q, Targets use t.log j →
      i.val+1 ∉ t.dag.atEvent (j.val+1))
    (top : Interval.Latest use t.log j) (late : Select.Interval.Late t.log (j.val+1))
    (upper : ∀ i ∈ w, j.val+1 ∉ t.dag.past (i.val+1)) :
    Pins.requiredBits q use k t + w.card ≤ (Pins.touched q t.log).card := by
  apply parallel_of_received log safe pair published outside
  rintro i (hit | mem)
  · exact Received.of_late (Targets.checkpoint top.hit) late fun old ↦
      (t.dag.ranked old).not_ge (Nat.succ_le_succ (top.last _ hit))
  · exact Received.of_late (Targets.checkpoint top.hit) late (upper i mem)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
