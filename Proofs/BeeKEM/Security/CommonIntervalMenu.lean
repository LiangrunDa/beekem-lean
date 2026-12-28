module

public import Proofs.BeeKEM.Security.CommonIntervalValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

variable {m q k : Nat} {use : Access m} {t : Transcript (User m)}
  {lo hi : Slot q} {x : User m}

abbrev width (m q : Nat) := Select.Interval.width m q * (q+1) + 1

def index (b : Option (User m)) (lo hi : Slot q) : Fin (width m q) :=
  (finProdFinEquiv (Select.Interval.index b lo, hi)).succ

def menu (m q : Nat) : Common.Menu m q (width m q) where
  mask := Fin.cases (blank m q) fun j ↦
    let pair : Fin (Select.Interval.width m q) × Slot q := finProdFinEquiv.symm j
    (Select.Interval.menu m q).mask pair.2 pair.1
  fallback := 0

theorem entry_zero (m q : Nat) : (menu m q).mask 0 = blank m q := rfl

theorem entry (b : Option (User m)) (lo hi : Slot q) :
    (menu m q).mask (index b lo hi) = Select.Interval.mask b lo hi := by
  simp only [menu, index, Fin.cases_succ, Equiv.symm_apply_apply, Select.Interval.entry]

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  ((Select.Interval.width_poly pm pq).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 1)

def Covers (q : Nat) (use : Access m) (t : Transcript (User m)) : Prop :=
  ∀ hi : Slot q, Latest use t.log hi →
    Select.Interval.Late t.log (hi.val+1) ∨
      ∃ lo x, After use t.log lo ∧ Select.Interval.Recovery t.dag t.log lo hi x

theorem Covers.of_shared
    (recover : ∀ i : Slot q, Targets use t.log i → Select.Interval.Recovery t.dag t.log lo i x) :
    Covers q use t := fun _ top ↦
  .inr ⟨lo, x, fun _ hit ↦ (recover _ hit).ordered, recover _ top.hit⟩

theorem Covers.of_late
    (late : ∀ i : Slot q, Targets use t.log i → Select.Interval.Late t.log (i.val+1)) :
    Covers q use t := fun _ top ↦ .inl (late _ top.hit)

theorem Covers.exists_mask (cover : Covers q use t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : ∃ r, ValidMask use k t ((menu m q).mask r) := by
  by_cases hit : ∃ i : Slot q, Targets use t.log i
  · obtain ⟨top, last⟩ := exists_latest hit
    rcases cover top last with late | ⟨start, b, range, recover⟩
    · refine ⟨index none 0 top, ?_⟩
      rw [entry]
      exact valid_of_late log safe last late
    · refine ⟨index (some b) start top, ?_⟩
      rw [entry]
      exact valid_of_recovery log safe last range recover
  · exact ⟨0, valid_of_empty hit⟩

theorem Covers.chosen (cover : Covers q use t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : (menu m q).chosen k use t = true :=
  ((menu m q).chosen_iff k use t).mpr (cover.exists_mask log safe)

theorem chosen_of_recovery (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (after : After use t.log lo)
    (recover : Select.Interval.Recovery t.dag t.log lo hi x) :
    (menu m q).chosen k use t = true := by
  refine ((menu m q).chosen_iff k use t).mpr ⟨index (some x) lo hi, ?_⟩
  rw [entry]
  exact valid_of_recovery log safe top after recover

theorem chosen_of_shared (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (recover : ∀ i : Slot q, Targets use t.log i → Select.Interval.Recovery t.dag t.log lo i x) :
    (menu m q).chosen k use t = true :=
  (Covers.of_shared recover).chosen log safe

theorem chosen_of_empty (miss : ¬ ∃ i : Slot q, Targets use t.log i) :
    (menu m q).chosen k use t = true :=
  ((menu m q).chosen_iff k use t).mpr ⟨0, valid_of_empty miss⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
