module

public import Proofs.BeeKEM.Security.CommonIntervalSwitches

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

variable {m q k d L : Nat} {t : Transcript (User m)} {use : Access m} {M : Mask m q}
  {domain : Finset (Slot q)} {i lo hi : Slot q} {u : Option (User m)}

def requested (q : Nat) (use : Access m) (t : Transcript (User m)) : Finset (Slot q) :=
  Finset.univ.filter fun i ↦ target use t.log i

theorem mem_requested : i ∈ requested q use t ↔ Targets use t.log i := by
  simp only [requested, Finset.mem_filter, Finset.mem_univ, true_and, target_iff]

theorem requested_count (q : Nat) (use : Access m) (t : Transcript (User m)) :
    (requested q use t).card ≤ challengeCount t.log := by
  have count : (requested q use t).card ≤ (Scan.requested t.log).card := by
    apply Finset.card_le_card_of_injOn (fun j : Slot q ↦ j.val+1)
    · intro j h
      exact Scan.mem_requested.mpr (Targets.checkpoint (mem_requested.mp h)).1
    · exact fun _ _ _ _ eq ↦ Fin.ext (Nat.succ.inj eq)
  refine count.trans ?_
  generalize t.log = qs
  rw [Scan.requested, challengeCount]
  refine (List.toFinset_card_le _).trans ?_
  induction qs with
  | nil => exact le_rfl
  | cons r tail ih =>
    cases r <;> simp [Query.isChallenge, List.countP_cons] <;> omega

namespace Template

variable {F : Fin L → Lottery.Sharing.Layout m q} {j : Fin L} (pos : 0 < L)

theorem works_of_parallel (entry : F j = switches M.initial domain)
    (ok : ValidMask use k t M) (allowed : ∀ l, M.row l = true → l ∈ domain)
    (available : ∀ l ∈ Pins.issued q t ∩ domain, M.row l = true)
    (pair : Pins.Parallel t.dag (Pins.issued q t ∩ domain))
    (few : (requested q use t).card ≤ d) : (layout F pos).Works k use t d j := by
  let wave := Pins.issued q t ∩ domain
  let w := wave \ requested q use t
  have sub : w ⊆ wave := Finset.sdiff_subset
  have parallel : Pins.Parallel t.dag w :=
    fun a ha b hb diff ↦ pair a (sub ha) b (sub hb) diff
  apply switches_after pos entry ok allowed parallel _ (fun i mem ↦ available i (sub mem))
  · apply le_trans _ few
    apply Finset.card_le_card
    intro l hl
    obtain ⟨old, active⟩ := Finset.mem_inter.mp hl
    obtain ⟨issued, out⟩ := Finset.mem_sdiff.mp old
    exact by_contra fun miss ↦ out (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨issued, active⟩, miss⟩)
  · intro a ha b hit seen
    have ne : a ≠ b := fun eq ↦ (Finset.mem_sdiff.mp ha).2
      (mem_requested.mpr (eq.symm ▸ hit))
    have member : b ∈ wave := Finset.mem_inter.mpr
      ⟨Pins.mem_issued.mpr hit.2, allowed _ (ok.1 _ hit)⟩
    exact (Finset.mem_insert.mp seen).elim (fun eq ↦ ne (Fin.ext (Nat.succ.inj eq)))
      (pair a (sub ha) b member ne).2.1

theorem works_of_refresh (entry : F j =
      switches (fun b ↦ decide (some b ≠ u)) (Finset.Icc lo hi))
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Interval.Latest use t.log hi) (after : Interval.After use t.log lo)
    (active : Interval.Refresh t.dag t.log u lo hi) (wallet : Interval.Released t.dag t.log u lo hi)
    (pair : Pins.Parallel t.dag (Pins.issued q t ∩ Finset.Icc lo hi))
    (few : (requested q use t).card ≤ d) : (layout F pos).Works k use t d j := by
  have ok := Interval.valid_of_refresh log safe top after active wallet
  have le := after _ top.hit
  apply works_of_parallel pos entry ok _ _ pair few
  · exact fun _ h ↦ Finset.mem_Icc.mpr ((Select.Interval.row_iff le).mp h)
  · exact fun _ h ↦ (Select.Interval.row_iff le).mpr (Finset.mem_Icc.mp (Finset.mem_inter.mp h).2)

theorem works_of_late (entry : F j = switches (fun _ ↦ true) (Finset.Iic hi))
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Interval.Latest use t.log hi) (late : Select.Interval.Late t.log (hi.val+1))
    (pair : Pins.Parallel t.dag (Pins.issued q t ∩ Finset.Iic hi))
    (few : (requested q use t).card ≤ d) : (layout F pos).Works k use t d j := by
  have ok := Interval.valid_of_late log safe top late
  apply works_of_parallel pos (M := Select.Interval.mask none 0 hi) entry ok _ _ pair few
  · exact fun _ h ↦ Finset.mem_Iic.mpr ((Select.Interval.row_iff (Fin.zero_le _)).mp h).2
  · exact fun _ h ↦ (Select.Interval.row_iff (Fin.zero_le _)).mpr
      ⟨Fin.zero_le _, Finset.mem_Iic.mp (Finset.mem_inter.mp h).2⟩

def starts (m q : Nat) : Fin (q+2) → Lottery.Sharing.Layout m q :=
  Fin.cases (switches (fun _ ↦ false) ∅) fun j ↦ switches (fun _ ↦ true) (Finset.Iic j)

def prefixes (m q : Nat) := layout (starts m q) (Nat.succ_pos _)

theorem prefixes_empty (miss : ¬ ∃ l : Slot q, Targets use t.log l) :
    (prefixes m q).Supports k use t d := by
  refine ⟨0, ∅, fun _ ↦ false, Nat.zero_le _, ?_⟩
  intro x _
  have eq : starts m q 0 = switches (fun _ ↦ false) ∅ := rfl
  rw [prefixes, switches_eq _ eq]
  simpa only [Finset.notMem_empty, ite_false, Interval.blank] using
    (Interval.valid_of_empty (k := k) miss)

theorem supports_prefixes (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (later : ∀ l : Slot q, Interval.Latest use t.log l → Select.Interval.Late t.log (l.val+1))
    (parallel : ∀ l : Slot q, Interval.Latest use t.log l →
      Pins.Parallel t.dag (Pins.issued q t ∩ Finset.Iic l))
    (few : (requested q use t).card ≤ d) : (prefixes m q).Supports k use t d := by
  by_cases hit : ∃ l : Slot q, Targets use t.log l
  · obtain ⟨l, top⟩ := Interval.exists_latest hit
    have eq : starts m q l.succ = switches (fun _ ↦ true) (Finset.Iic l) := by
      simp only [starts, Fin.cases_succ]
    exact ⟨_, works_of_late _ eq log safe top (later l top) (parallel l top) few⟩
  · exact prefixes_empty hit

theorem not_scarce_of_prefixes (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (later : ∀ l : Slot q, Interval.Latest use t.log l → Select.Interval.Late t.log (l.val+1))
    (parallel : ∀ l : Slot q, Interval.Latest use t.log l →
      Pins.Parallel t.dag (Pins.issued q t ∩ Finset.Iic l))
    (few : (requested q use t).card ≤ d) :
    ¬ Sample.scarce (prefixes m q).menu k use t ((q+2)*2^d) :=
  (supports_prefixes log safe later parallel few).not_scarce

end Template
end Proofs.BeeKEM.Security.Live.Wide.Select.Common
