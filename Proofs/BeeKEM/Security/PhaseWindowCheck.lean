module

public import Proofs.BeeKEM.Security.PhaseWindowMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}

variable (C : Common.Menu m q L) (use : Common.Access m) (k : Nat) (t : Transcript (User m))

def available : Bool :=
  (List.finRange L).any fun r ↦
    Scan.rostered (C.mask r) t.dag t.log && Scan.outsideWallet (C.mask r) t.log k

def checkRows : Bool :=
  (List.finRange (q+1)).all fun i ↦
    !(Common.target use t.log i) || (List.finRange L).any fun r ↦
      (C.mask r).row i && Scan.walletRule k i (C.mask r) t.dag t.log

def check : Bool := available C k t && checkRows C use k t

theorem available_iff : available C k t = true ↔ ∃ r, usable k t (C.mask r) := by
  simp only [available, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Scan.rostered_iff, Scan.outsideWallet_iff, usable]

theorem checkRows_iff : checkRows C use k t = true ↔ Separate C use k t := by
  simp only [checkRows, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, true_and, Bool.and_eq_true, Scan.walletRule_iff,
    Separate, protects, usable, ← Common.target_iff]
  apply forall_congr'
  intro i
  cases Common.target use t.log i <;> simp

theorem check_iff : check C use k t = true ↔ ∀ w, C.chosen k use (clip w (w+1) t) = true := by
  rw [check, Bool.and_eq_true, available_iff,checkRows_iff]
  constructor
  · rintro ⟨base,ok⟩ w
    exact single_chosen C (by omega) base ok
  intro all
  obtain ⟨r,ok⟩ := (chosen_iff C).mp (all 0)
  have base : ∃ r, usable k t (C.mask r) := ⟨r,ok.2⟩
  exact ⟨base,(separate_iff C base).mpr fun w _ ↦ all w⟩

theorem design_of_check (pass : check C use k t = true) (short : hi-lo ≤ 1)
    {y : Transcript (User m)} (dag : y.dag = t.dag) (log : y.log = window lo hi t.log) :
    (C.design k use).ok y = true := by
  rw [check, Bool.and_eq_true, available_iff,checkRows_iff] at pass
  obtain ⟨r,ok⟩ := (chosen_iff C).mp (single_chosen C short pass.1 pass.2)
  apply (C.chosen_iff ..).mpr
  refine ⟨r,?_⟩
  rw [Common.ValidMask, dag, log]
  exact cover_iff.mp ok

theorem interval_check (real : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (ok : ∀ i : Wide.Slot q, Common.Targets use t.log i → Select.Interval.Good i t) :
    check (Common.Interval.menu m q) use k t = true := by
  rw [check,Bool.and_eq_true,available_iff,checkRows_iff,← singleMenu_interval]
  refine ⟨⟨0,singleMenu_zero _⟩,separate_menu _ (perTarget_of_roster _ real safe ?_)⟩
  exact fun i hit ↦ (Select.Interval.menu m q).coversRoster_of_required ((ok i hit).covers k)

end Proofs.BeeKEM.Security.Live.Phase
